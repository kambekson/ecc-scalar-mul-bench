use core::cell::Cell;
use crate::u256::{
    add256, add_mod_u256, ct_cswap, ct_is_zero_u256, ct_select, sub256, sub_mod_u256, U256,
};

#[derive(Clone, Copy, Default, Debug)]
pub struct OpCounters {
    pub m: u64,
    pub s: u64,
    pub i: u64,
    pub a: u64,
    pub c: u64,
    pub cswap: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CurveTag {
    Generic,
    Secp256k1,
    P256,
    Curve25519,
}

pub struct MontField<const COUNT_OPS: bool> {
    pub p: U256,
    pub r_mont: U256,
    pub r2_mont: U256,
    pub p_minus_2: U256,
    pub n0_prime: u64,
    pub tag: CurveTag,
    pub cnt: Cell<OpCounters>,
}

impl<const COUNT_OPS: bool> MontField<COUNT_OPS> {
    pub fn new(modulus: U256, tag: CurveTag) -> Self {
        assert!(modulus.is_odd() && modulus >= U256::from_u64(3), "Modulus must be odd >= 3");
        let (p_minus_2, _) = sub256(&modulus, &U256::from_u64(2));

        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(modulus.d[0].wrapping_mul(inv)));
        }
        let n0_prime = 0u64.wrapping_sub(inv);

        let mut cur = U256::ONE;
        for _ in 0..256 {
            cur = add_mod_u256(&cur, &cur, &modulus);
        }
        let r_mont = cur;
        for _ in 0..256 {
            cur = add_mod_u256(&cur, &cur, &modulus);
        }
        let r2_mont = cur;

        Self {
            p: modulus,
            r_mont,
            r2_mont,
            p_minus_2,
            n0_prime,
            tag,
            cnt: Cell::new(OpCounters::default()),
        }
    }

    #[inline]
    pub fn reset(&self) {
        self.cnt.set(OpCounters::default());
    }

    #[inline]
    pub fn snapshot(&self) -> OpCounters {
        self.cnt.get()
    }

    #[inline]
    fn bump<F: FnOnce(&mut OpCounters)>(&self, f: F) {
        if COUNT_OPS {
            let mut c = self.cnt.get();
            f(&mut c);
            self.cnt.set(c);
        }
    }

    #[inline]
    pub fn mont_mul_raw(&self, a: &U256, b: &U256) -> U256 {
        let mut t = [0u64; 5];
        for i in 0..4 {
            let mut c = 0u128;
            let bi = b.d[i] as u128;
            for j in 0..4 {
                let prod = (t[j] as u128) + (a.d[j] as u128) * bi + c;
                t[j] = prod as u64;
                c = prod >> 64;
            }
            let sum_t4 = (t[4] as u128) + c;
            t[4] = sum_t4 as u64;
            let t5 = (sum_t4 >> 64) as u64;

            let m = t[0].wrapping_mul(self.n0_prime) as u128;
            let p0 = (t[0] as u128) + m * (self.p.d[0] as u128);
            c = p0 >> 64;
            for j in 1..4 {
                let prod = (t[j] as u128) + m * (self.p.d[j] as u128) + c;
                t[j - 1] = prod as u64;
                c = prod >> 64;
            }
            let sum_hi = (t[4] as u128) + c;
            t[3] = sum_hi as u64;
            t[4] = t5.wrapping_add((sum_hi >> 64) as u64);
        }
        let lo = U256::new([t[0], t[1], t[2], t[3]]);
        let (diff, br) = sub256(&lo, &self.p);
        let pick_diff = t[4] | (1 - br);
        ct_select(&lo, &diff, pick_diff)
    }

    #[inline]
    pub fn to_mont(&self, a_norm: &U256) -> U256 {
        self.mont_mul_raw(a_norm, &self.r2_mont)
    }

    #[inline]
    pub fn to_normal(&self, a_mont: &U256) -> U256 {
        self.mont_mul_raw(a_mont, &U256::ONE)
    }

    #[inline]
    pub fn zero(&self) -> U256 {
        U256::ZERO
    }

    #[inline]
    pub fn one(&self) -> U256 {
        self.r_mont
    }

    #[inline]
    fn add_raw(&self, a: &U256, b: &U256) -> U256 {
        let (sum, c) = add256(a, b);
        let (diff, br) = sub256(&sum, &self.p);
        ct_select(&sum, &diff, c | (1 - br))
    }

    #[inline]
    pub fn add(&self, a: &U256, b: &U256) -> U256 {
        self.bump(|c| c.a += 1);
        self.add_raw(a, b)
    }

    #[inline]
    pub fn sub(&self, a: &U256, b: &U256) -> U256 {
        self.bump(|c| c.a += 1);
        let (diff, br) = sub256(a, b);
        let (sum, _) = add256(&diff, &self.p);
        ct_select(&diff, &sum, br)
    }

    #[inline]
    pub fn neg(&self, a: &U256) -> U256 {
        self.bump(|c| c.a += 1);
        let (diff, br) = sub256(&U256::ZERO, a);
        let (sum, _) = add256(&diff, &self.p);
        ct_select(&diff, &sum, br)
    }

    #[inline]
    pub fn mul(&self, a: &U256, b: &U256) -> U256 {
        self.bump(|c| c.m += 1);
        self.mont_mul_raw(a, b)
    }

    #[inline]
    pub fn sqr(&self, a: &U256) -> U256 {
        self.bump(|c| c.s += 1);
        self.mont_mul_raw(a, a)
    }

    #[inline]
    pub fn const_mul(&self, a: &U256, c_val: u64) -> U256 {
        self.bump(|c| c.c += 1);
        if c_val == 0 {
            return U256::ZERO;
        }
        if c_val == 1 {
            return *a;
        }
        if c_val == 2 {
            return self.add_raw(a, a);
        }
        if c_val == 3 {
            let a2 = self.add_raw(a, a);
            return self.add_raw(&a2, a);
        }
        if c_val == 4 {
            let t = self.add_raw(a, a);
            return self.add_raw(&t, &t);
        }
        if c_val == 8 {
            let t = self.add_raw(a, a);
            let t = self.add_raw(&t, &t);
            return self.add_raw(&t, &t);
        }
        if c_val <= 64 {
            let mut res = U256::ZERO;
            let mut base = *a;
            let mut k = c_val;
            while k != 0 {
                if (k & 1) != 0 {
                    res = self.add_raw(&res, &base);
                }
                k >>= 1;
                if k != 0 {
                    base = self.add_raw(&base, &base);
                }
            }
            return res;
        }
        self.mont_mul_raw(a, &self.to_mont(&U256::from_u64(c_val)))
    }

    #[inline]
    pub fn const_mul_mont(&self, a: &U256, c_mont: &U256) -> U256 {
        self.bump(|c| c.c += 1);
        self.mont_mul_raw(a, c_mont)
    }

    #[inline]
    pub fn cswap(&self, a: &mut U256, b: &mut U256, swap: u64) {
        self.bump(|c| c.cswap += 1);
        ct_cswap(a, b, swap);
    }

    #[inline]
    pub fn inv(&self, a: &U256) -> U256 {
        self.bump(|c| c.i += 1);
        assert!(!a.is_zero(), "Modular inverse of zero");
        self.inv_raw_dispatch(a)
    }

    #[inline]
    pub fn inv_ct_safe(&self, a: &U256) -> U256 {
        self.bump(|c| c.i += 1);
        self.inv_raw_dispatch(a)
    }

    fn inv_raw_dispatch(&self, a: &U256) -> U256 {
        match self.tag {
            CurveTag::Secp256k1 => self.inv_secp256k1_raw(a),
            CurveTag::Curve25519 => self.inv_25519_raw(a),
            CurveTag::P256 => self.inv_p256_raw(a),
            CurveTag::Generic => {
                let mut res = self.r_mont;
                let bits = self.p_minus_2.bit_length();
                let mut i = bits - 1;
                while i >= 0 {
                    res = self.mont_mul_raw(&res, &res);
                    let prod = self.mont_mul_raw(&res, a);
                    res = ct_select(&res, &prod, self.p_minus_2.get_bit(i));
                    i -= 1;
                }
                ct_select(&res, &U256::ZERO, ct_is_zero_u256(a))
            }
        }
    }

    pub fn inv_egcd_normal(&self, a_norm: &U256) -> U256 {
        self.bump(|c| c.i += 1);
        assert!(!a_norm.is_zero(), "Modular inverse of zero");
        let mut u = *a_norm;
        let mut v = self.p;
        let mut x1 = U256::ONE;
        let mut x2 = U256::ZERO;
        let (mut p1, _) = add256(&self.p, &U256::ONE);
        p1.shr1();
        let p_plus_1_half = p1;

        let half_mod_p = |x: U256| -> U256 {
            let mut h = x;
            let odd = h.is_odd();
            h.shr1();
            if odd {
                let (res, _) = add256(&h, &p_plus_1_half);
                res
            } else {
                h
            }
        };

        while u != U256::ONE && v != U256::ONE {
            while !u.is_odd() {
                u.shr1();
                x1 = half_mod_p(x1);
            }
            while !v.is_odd() {
                v.shr1();
                x2 = half_mod_p(x2);
            }
            if u >= v {
                let (d, _) = sub256(&u, &v);
                u = d;
                x1 = sub_mod_u256(&x1, &x2, &self.p);
            } else {
                let (d, _) = sub256(&v, &u);
                v = d;
                x2 = sub_mod_u256(&x2, &x1, &self.p);
            }
        }
        if u == U256::ONE { x1 } else { x2 }
    }

    pub fn batch_inv(&self, values: &[U256]) -> Result<Vec<U256>, &'static str> {
        if values.is_empty() {
            return Ok(Vec::new());
        }
        for v in values {
            if v.is_zero() {
                return Err("zero in inversion batch");
            }
        }
        let mut prefix = Vec::with_capacity(values.len());
        prefix.push(values[0]);
        for i in 1..values.len() {
            prefix.push(self.mul(&prefix[i - 1], &values[i]));
        }
        let mut u = self.inv(prefix.last().unwrap());
        let mut out = vec![U256::ZERO; values.len()];
        for i in (1..values.len()).rev() {
            out[i] = self.mul(&u, &prefix[i - 1]);
            u = self.mul(&u, &values[i]);
        }
        out[0] = u;
        Ok(out)
    }

    #[inline]
    fn sqr_n_raw(&self, mut x: U256, n: usize) -> U256 {
        for _ in 0..n {
            x = self.mont_mul_raw(&x, &x);
        }
        x
    }

    fn inv_secp256k1_raw(&self, a: &U256) -> U256 {
        let a2 = self.mont_mul_raw(a, a);
        let x2 = self.mont_mul_raw(&a2, a);
        let x2_2 = self.mont_mul_raw(&x2, &x2);
        let x3 = self.mont_mul_raw(&x2_2, a);
        let x6 = self.mont_mul_raw(&self.sqr_n_raw(x3, 3), &x3);
        let x9 = self.mont_mul_raw(&self.sqr_n_raw(x6, 3), &x3);
        let x11 = self.mont_mul_raw(&self.sqr_n_raw(x9, 2), &x2);
        let x22 = self.mont_mul_raw(&self.sqr_n_raw(x11, 11), &x11);
        let x44 = self.mont_mul_raw(&self.sqr_n_raw(x22, 22), &x22);
        let x88 = self.mont_mul_raw(&self.sqr_n_raw(x44, 44), &x44);
        let x176 = self.mont_mul_raw(&self.sqr_n_raw(x88, 88), &x88);
        let x220 = self.mont_mul_raw(&self.sqr_n_raw(x176, 44), &x44);
        let x223 = self.mont_mul_raw(&self.sqr_n_raw(x220, 3), &x3);
        let t1 = self.mont_mul_raw(&self.sqr_n_raw(x223, 23), &x22);
        let t2 = self.mont_mul_raw(&self.sqr_n_raw(t1, 5), a);
        let t3 = self.mont_mul_raw(&self.sqr_n_raw(t2, 3), &x2);
        self.mont_mul_raw(&self.sqr_n_raw(t3, 2), a)
    }

    fn inv_25519_raw(&self, a: &U256) -> U256 {
        let z2 = self.mont_mul_raw(a, a);
        let z9 = self.mont_mul_raw(&self.sqr_n_raw(z2, 2), a);
        let z11 = self.mont_mul_raw(&z9, &z2);
        let z11_2 = self.mont_mul_raw(&z11, &z11);
        let z2_5_0 = self.mont_mul_raw(&z11_2, &z9);
        let t1 = self.mont_mul_raw(&self.sqr_n_raw(z2_5_0, 5), &z2_5_0);
        let t2 = self.mont_mul_raw(&self.sqr_n_raw(t1, 10), &t1);
        let t3 = self.mont_mul_raw(&self.sqr_n_raw(t2, 20), &t2);
        let t4 = self.mont_mul_raw(&self.sqr_n_raw(t3, 10), &t1);
        let t5 = self.mont_mul_raw(&self.sqr_n_raw(t4, 50), &t4);
        let t6 = self.mont_mul_raw(&self.sqr_n_raw(t5, 100), &t5);
        let t7 = self.mont_mul_raw(&self.sqr_n_raw(t6, 50), &t4);
        self.mont_mul_raw(&self.sqr_n_raw(t7, 5), &z11)
    }

    fn inv_p256_raw(&self, a: &U256) -> U256 {
        let a2 = self.mont_mul_raw(a, a);
        let e2 = self.mont_mul_raw(&a2, a);
        let e4 = self.mont_mul_raw(&self.sqr_n_raw(e2, 2), &e2);
        let e8 = self.mont_mul_raw(&self.sqr_n_raw(e4, 4), &e4);
        let e16 = self.mont_mul_raw(&self.sqr_n_raw(e8, 8), &e8);
        let e32 = self.mont_mul_raw(&self.sqr_n_raw(e16, 16), &e16);
        let mut r = self.mont_mul_raw(&self.sqr_n_raw(e32, 32), a);
        r = self.mont_mul_raw(&self.sqr_n_raw(r, 128), &e32);
        r = self.mont_mul_raw(&self.sqr_n_raw(r, 32), &e32);
        r = self.mont_mul_raw(&self.sqr_n_raw(r, 16), &e16);
        r = self.mont_mul_raw(&self.sqr_n_raw(r, 8), &e8);
        r = self.mont_mul_raw(&self.sqr_n_raw(r, 4), &e4);
        r = self.mont_mul_raw(&self.sqr_n_raw(r, 2), &e2);
        self.mont_mul_raw(&self.sqr_n_raw(r, 2), a)
    }
}
