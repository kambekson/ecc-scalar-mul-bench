use std::cmp::Ordering;
use std::sync::OnceLock;

use crate::hash::{rfc6979_generate_k_sha256, sha256};
use crate::montgomery::{CurveTag, MontField};
use crate::u256::{
    add256, add512, add_mod_u256, inv_mod_prime_u256, mod_reduce_512, mul_mod_u256, mul_u256,
    sub256, sub512, sub_mod_u256, U256, U512,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AffPt {
    pub x: U256,
    pub y: U256,
    pub inf: bool,
}

impl Default for AffPt {
    fn default() -> Self {
        Self {
            x: U256::ZERO,
            y: U256::ZERO,
            inf: true,
        }
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub struct JacPt {
    pub x: U256,
    pub y: U256,
    pub z: U256,
}

#[derive(Clone, Copy, Default, Debug)]
pub struct RcbPt {
    pub x: U256,
    pub y: U256,
    pub z: U256,
}

#[derive(Clone, Copy, Default, Debug)]
pub struct GLVSplit {
    pub k1_neg: bool,
    pub k1_abs: U256,
    pub k2_neg: bool,
    pub k2_abs: U256,
}

#[allow(dead_code)]
pub struct Params {
    pub p: U256,
    pub n: U256,
    pub gx: U256,
    pub gy: U256,
    pub beta: U256,
    pub lambda: U256,
    pub a1: U256,
    pub neg_b1: U256,
    pub a2: U256,
    pub b2: U256,
    pub g1: U256,
    pub g2: U256,
    pub beta_mont: U256,
    pub b_mont: U256,
    pub g_norm: AffPt,
    pub g_mont: AffPt,
}

pub fn params() -> &'static Params {
    static PARAMS: OnceLock<Params> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let p = U256::from_hex("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
        let n = U256::from_hex("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
        let gx = U256::from_hex("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
        let gy = U256::from_hex("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8");
        let beta = U256::from_hex("7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee");
        let lambda = U256::from_hex("5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72");
        let a1 = U256::from_hex("3086d221a7d46bcde86c90e49284eb15");
        let neg_b1 = U256::from_hex("e4437ed6010e88286f547fa90abfe4c3");
        let a2 = U256::from_hex("114ca50f7a8e2f3f657c1108d9d44cfd8");
        let b2 = a1;

        let mut half_n = n;
        half_n.shr1();
        let mut half_n512 = U512::default();
        half_n512.d[..4].copy_from_slice(&half_n.d);

        let compute_g = |v: &U256| -> U256 {
            let mut num = U512::default();
            num.d[6] = v.d[0];
            num.d[7] = v.d[1];
            let (num_r, _) = add512(&num, &half_n512);
            let (q, _) = crate::u256::div_u512_u256(&num_r, &n);
            q.low256()
        };
        let g1 = compute_g(&b2);
        let g2 = compute_g(&neg_b1);

        let f = MontField::<false>::new(p, CurveTag::Secp256k1);
        let beta_mont = f.to_mont(&beta);
        let b_mont = f.to_mont(&U256::from_u64(7));
        let g_norm = AffPt { x: gx, y: gy, inf: false };
        let g_mont = AffPt {
            x: f.to_mont(&gx),
            y: f.to_mont(&gy),
            inf: false,
        };
        Params {
            p,
            n,
            gx,
            gy,
            beta,
            lambda,
            a1,
            neg_b1,
            a2,
            b2,
            g1,
            g2,
            beta_mont,
            b_mont,
            g_norm,
            g_mont,
        }
    })
}

pub fn is_on_curve_norm<const C: bool>(pt: &AffPt, f: &MontField<C>, b_val: u64) -> bool {
    if pt.inf {
        return true;
    }
    if pt.x >= f.p || pt.y >= f.p {
        return false;
    }
    let x = f.to_mont(&pt.x);
    let y = f.to_mont(&pt.y);
    let b = f.to_mont(&U256::from_u64(b_val));
    let y2 = f.mont_mul_raw(&y, &y);
    let x2 = f.mont_mul_raw(&x, &x);
    let x3 = f.mont_mul_raw(&x2, &x);
    let rhs = add_mod_u256(&x3, &b, &f.p);
    f.to_normal(&y2) == f.to_normal(&rhs)
}

#[inline]
pub fn to_mont_pt<const C: bool>(pt: &AffPt, f: &MontField<C>) -> AffPt {
    if pt.inf {
        *pt
    } else {
        AffPt {
            x: f.to_mont(&pt.x),
            y: f.to_mont(&pt.y),
            inf: false,
        }
    }
}

#[inline]
pub fn to_normal_pt<const C: bool>(pt: &AffPt, f: &MontField<C>) -> AffPt {
    if pt.inf {
        *pt
    } else {
        AffPt {
            x: f.to_normal(&pt.x),
            y: f.to_normal(&pt.y),
            inf: false,
        }
    }
}

#[inline]
pub fn affine_neg<const C: bool>(pt: &AffPt, f: &MontField<C>) -> AffPt {
    if pt.inf {
        *pt
    } else {
        AffPt {
            x: pt.x,
            y: f.neg(&pt.y),
            inf: false,
        }
    }
}

pub fn affine_dbl<const C: bool>(pt: &AffPt, f: &MontField<C>) -> AffPt {
    if pt.inf || pt.y.is_zero() {
        return AffPt::default();
    }
    let x1_sq = f.sqr(&pt.x);
    let num = f.const_mul(&x1_sq, 3);
    let den = f.const_mul(&pt.y, 2);
    let lam = f.mul(&num, &f.inv(&den));
    let x3 = f.sub(&f.sub(&f.sqr(&lam), &pt.x), &pt.x);
    let y3 = f.sub(&f.mul(&lam, &f.sub(&pt.x, &x3)), &pt.y);
    AffPt {
        x: x3,
        y: y3,
        inf: false,
    }
}

pub fn affine_add<const C: bool>(p1: &AffPt, p2: &AffPt, f: &MontField<C>) -> AffPt {
    if p1.inf {
        return *p2;
    }
    if p2.inf {
        return *p1;
    }
    if p1.x == p2.x {
        if f.add(&p1.y, &p2.y).is_zero() {
            return AffPt::default();
        }
        return affine_dbl(p1, f);
    }
    let lam = f.mul(&f.sub(&p2.y, &p1.y), &f.inv(&f.sub(&p2.x, &p1.x)));
    let x3 = f.sub(&f.sub(&f.sqr(&lam), &p1.x), &p2.x);
    let y3 = f.sub(&f.mul(&lam, &f.sub(&p1.x, &x3)), &p1.y);
    AffPt {
        x: x3,
        y: y3,
        inf: false,
    }
}

#[inline]
pub fn jac_inf<const C: bool>(f: &MontField<C>) -> JacPt {
    JacPt {
        x: f.one(),
        y: f.one(),
        z: f.zero(),
    }
}

#[inline]
pub fn jac_from_affine<const C: bool>(pt: &AffPt, f: &MontField<C>) -> JacPt {
    if pt.inf {
        jac_inf(f)
    } else {
        JacPt {
            x: pt.x,
            y: pt.y,
            z: f.one(),
        }
    }
}

pub fn jac_to_affine<const C: bool>(pt: &JacPt, f: &MontField<C>) -> AffPt {
    if pt.z.is_zero() {
        return AffPt::default();
    }
    let z_inv = f.inv(&pt.z);
    let z2 = f.sqr(&z_inv);
    let z3 = f.mul(&z2, &z_inv);
    AffPt {
        x: f.mul(&pt.x, &z2),
        y: f.mul(&pt.y, &z3),
        inf: false,
    }
}

pub fn jac_dbl_a0<const C: bool>(pt: &JacPt, f: &MontField<C>) -> JacPt {
    if pt.z.is_zero() || pt.y.is_zero() {
        return jac_inf(f);
    }
    let a_ = f.sqr(&pt.x);
    let b_ = f.sqr(&pt.y);
    let c_ = f.sqr(&b_);
    let d_ = f.const_mul(&f.sub(&f.sub(&f.sqr(&f.add(&pt.x, &b_)), &a_), &c_), 2);
    let e_ = f.const_mul(&a_, 3);
    let f_ = f.sqr(&e_);
    let x3 = f.sub(&f_, &f.const_mul(&d_, 2));
    let y3 = f.sub(&f.mul(&e_, &f.sub(&d_, &x3)), &f.const_mul(&c_, 8));
    let z3 = f.const_mul(&f.mul(&pt.y, &pt.z), 2);
    JacPt { x: x3, y: y3, z: z3 }
}

pub fn jac_madd_a0<const C: bool>(p1: &JacPt, p2_aff: &AffPt, f: &MontField<C>) -> JacPt {
    if p2_aff.inf {
        return *p1;
    }
    if p1.z.is_zero() {
        return JacPt {
            x: p2_aff.x,
            y: p2_aff.y,
            z: f.one(),
        };
    }
    let z1z1 = f.sqr(&p1.z);
    let u2 = f.mul(&p2_aff.x, &z1z1);
    let s2 = f.mul(&p2_aff.y, &f.mul(&p1.z, &z1z1));
    let h = f.sub(&u2, &p1.x);
    let r = f.sub(&s2, &p1.y);
    if h.is_zero() {
        if r.is_zero() {
            return jac_dbl_a0(p1, f);
        }
        return jac_inf(f);
    }
    let hh = f.sqr(&h);
    let hhh = f.mul(&h, &hh);
    let v = f.mul(&p1.x, &hh);
    let x3 = f.sub(&f.sub(&f.sqr(&r), &hhh), &f.const_mul(&v, 2));
    let y3 = f.sub(&f.mul(&r, &f.sub(&v, &x3)), &f.mul(&p1.y, &hhh));
    let z3 = f.mul(&p1.z, &h);
    JacPt { x: x3, y: y3, z: z3 }
}

#[inline]
pub fn rcb_inf<const C: bool>(f: &MontField<C>) -> RcbPt {
    RcbPt {
        x: f.zero(),
        y: f.one(),
        z: f.zero(),
    }
}

#[inline]
pub fn rcb_from_affine<const C: bool>(pt: &AffPt, f: &MontField<C>) -> RcbPt {
    if pt.inf {
        rcb_inf(f)
    } else {
        RcbPt {
            x: pt.x,
            y: pt.y,
            z: f.one(),
        }
    }
}

pub fn rcb_to_affine<const C: bool>(pt: &RcbPt, f: &MontField<C>) -> AffPt {
    if pt.z.is_zero() {
        return AffPt::default();
    }
    let z_inv = f.inv(&pt.z);
    AffPt {
        x: f.mul(&pt.x, &z_inv),
        y: f.mul(&pt.y, &z_inv),
        inf: false,
    }
}

#[inline]
pub fn rcb_add_a0<const C: bool>(q: &RcbPt, r: &RcbPt, f: &MontField<C>, b: u64) -> RcbPt {
    let u = f.mul(&q.x, &r.x);
    let v = f.mul(&q.y, &r.y);
    let w = f.mul(&q.z, &r.z);
    let rr = f.sub(&f.sub(&f.mul(&f.add(&q.x, &q.y), &f.add(&r.x, &r.y)), &u), &v);
    let s = f.sub(&f.sub(&f.mul(&f.add(&q.x, &q.z), &f.add(&r.x, &r.z)), &u), &w);
    let t = f.sub(&f.sub(&f.mul(&f.add(&q.y, &q.z), &f.add(&r.y, &r.z)), &v), &w);
    let b3 = 3 * b;
    let h = f.const_mul(&w, b3);
    let ff = f.sub(&v, &h);
    let gg = f.add(&v, &h);
    let j = f.const_mul(&u, 3);
    let ell = f.const_mul(&s, b3);
    RcbPt {
        x: f.sub(&f.mul(&rr, &ff), &f.mul(&t, &ell)),
        y: f.add(&f.mul(&ff, &gg), &f.mul(&j, &ell)),
        z: f.add(&f.mul(&t, &gg), &f.mul(&rr, &j)),
    }
}

pub fn wnaf(mut k: U256, w: i32) -> Vec<i8> {
    let mut out = Vec::with_capacity(258);
    let mask = (1i32 << w) - 1;
    let half = 1i32 << (w - 1);
    let mod_w = 1i32 << w;
    while !k.is_zero() {
        let mut d: i8 = 0;
        if k.is_odd() {
            let mut rem = (k.d[0] & (mask as u64)) as i32;
            if rem >= half {
                rem -= mod_w;
            }
            d = rem as i8;
            if d > 0 {
                let dv = U256::from_u64(d as u64);
                let (tmp, _) = sub256(&k, &dv);
                k = tmp;
            } else if d < 0 {
                let dv = U256::from_u64((-d) as u64);
                let (tmp, _) = add256(&k, &dv);
                k = tmp;
            }
        }
        out.push(d);
        k.shr1();
    }
    out
}

pub fn glv_decompose(k_in: &U256) -> GLVSplit {
    let pr = params();
    let k = if *k_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&k_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *k_in
    };
    let approx_quot = |scalar: &U256, g: &U256| -> U256 {
        let p = mul_u256(scalar, g);
        let mut c = U256::new([p.d[6], p.d[7], 0, 0]);
        let rnd = (p.d[5] >> 63) & 1;
        if rnd != 0 {
            let (tmp, _) = add256(&c, &U256::ONE);
            c = tmp;
        }
        c
    };
    let c1 = approx_quot(&k, &pr.g1);
    let c2 = approx_quot(&k, &pr.g2);

    let mut k_512 = U512::default();
    k_512.d[..4].copy_from_slice(&k.d);
    let t1 = mul_u256(&c1, &pr.a1);
    let t2 = mul_u256(&c2, &pr.a2);
    let (t_sum, _) = add512(&t1, &t2);

    let (k1_neg, k1_abs) = if k_512.cmp_u512(&t_sum) != Ordering::Less {
        let (diff, _) = sub512(&k_512, &t_sum);
        (false, diff.low256())
    } else {
        let (diff, _) = sub512(&t_sum, &k_512);
        (true, diff.low256())
    };

    let u1 = mul_u256(&c1, &pr.neg_b1);
    let u2 = mul_u256(&c2, &pr.b2);
    let (k2_neg, k2_abs) = if u1.cmp_u512(&u2) != Ordering::Less {
        let (diff, _) = sub512(&u1, &u2);
        (false, diff.low256())
    } else {
        let (diff, _) = sub512(&u2, &u1);
        (true, diff.low256())
    };

    GLVSplit {
        k1_neg,
        k1_abs,
        k2_neg,
        k2_abs,
    }
}

pub fn normalize_scalar_pt<const C: bool>(
    k_in: &U256,
    k_neg: bool,
    pt_mont: &AffPt,
    f: &MontField<C>,
) -> (U256, AffPt) {
    if pt_mont.inf || k_in.is_zero() {
        return (U256::ZERO, AffPt::default());
    }
    let pr = params();
    let k = if *k_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&k_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *k_in
    };
    if k.is_zero() {
        return (U256::ZERO, AffPt::default());
    }
    if k_neg {
        (k, affine_neg(pt_mont, f))
    } else {
        (k, *pt_mont)
    }
}

pub fn scalar_mul_affine<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    k_neg: bool,
) -> AffPt {
    let (k, pt) = normalize_scalar_pt(k_in, k_neg, &to_mont_pt(pt_norm, f), f);
    if k.is_zero() || pt.inf {
        return AffPt::default();
    }
    let mut res = AffPt::default();
    let nbits = k.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = affine_dbl(&res, f);
        if k.get_bit(i) != 0 {
            res = affine_add(&res, &pt, f);
        }
        i -= 1;
    }
    to_normal_pt(&res, f)
}

pub fn scalar_mul_jacobian<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    k_neg: bool,
) -> AffPt {
    let (k, pt) = normalize_scalar_pt(k_in, k_neg, &to_mont_pt(pt_norm, f), f);
    if k.is_zero() || pt.inf {
        return AffPt::default();
    }
    let mut res = jac_inf(f);
    let nbits = k.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = jac_dbl_a0(&res, f);
        if k.get_bit(i) != 0 {
            res = jac_madd_a0(&res, &pt, f);
        }
        i -= 1;
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

pub fn build_wnaf_table_mont<const C: bool>(
    pt_mont: &AffPt,
    w: i32,
    f: &MontField<C>,
) -> Vec<AffPt> {
    let count = 1usize << (w - 2);
    if count == 1 {
        return vec![*pt_mont];
    }
    let p2_jac = jac_dbl_a0(&jac_from_affine(pt_mont, f), f);
    let p2_aff = jac_to_affine(&p2_jac, f);
    let mut jac_pts = Vec::with_capacity(count);
    jac_pts.push(jac_from_affine(pt_mont, f));
    for _ in 1..count {
        let next = jac_madd_a0(jac_pts.last().unwrap(), &p2_aff, f);
        jac_pts.push(next);
    }
    let zs: Vec<U256> = jac_pts[1..].iter().map(|p| p.z).collect();
    let z_invs = f.batch_inv(&zs).unwrap();
    let mut table = Vec::with_capacity(count);
    table.push(*pt_mont);
    for i in 1..count {
        let zi = z_invs[i - 1];
        let zi2 = f.sqr(&zi);
        let zi3 = f.mul(&zi2, &zi);
        table.push(AffPt {
            x: f.mul(&jac_pts[i].x, &zi2),
            y: f.mul(&jac_pts[i].y, &zi3),
            inf: false,
        });
    }
    table
}

pub fn scalar_mul_wnaf_online_mont<const C: bool>(
    k_in: &U256,
    table_mont: &[AffPt],
    w: i32,
    f: &MontField<C>,
) -> AffPt {
    if k_in.is_zero() {
        return AffPt::default();
    }
    let digits = wnaf(*k_in, w);
    let mut res = jac_inf(f);
    for &d in digits.iter().rev() {
        res = jac_dbl_a0(&res, f);
        if d > 0 {
            res = jac_madd_a0(&res, &table_mont[(d >> 1) as usize], f);
        } else if d < 0 {
            let q = &table_mont[((-d) >> 1) as usize];
            res = jac_madd_a0(
                &res,
                &AffPt {
                    x: q.x,
                    y: f.neg(&q.y),
                    inf: false,
                },
                f,
            );
        }
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

pub fn scalar_mul_wnaf<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    w: i32,
    k_neg: bool,
) -> AffPt {
    let (k, pt) = normalize_scalar_pt(k_in, k_neg, &to_mont_pt(pt_norm, f), f);
    if k.is_zero() || pt.inf {
        return AffPt::default();
    }
    let table = build_wnaf_table_mont(&pt, w, f);
    scalar_mul_wnaf_online_mont(&k, &table, w, f)
}

pub fn scalar_mul_glv_wnaf<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    w: i32,
    k_neg: bool,
) -> AffPt {
    let (k, pt) = normalize_scalar_pt(k_in, k_neg, &to_mont_pt(pt_norm, f), f);
    if k.is_zero() || pt.inf {
        return AffPt::default();
    }
    let pr = params();
    let beta_m = f.to_mont(&pr.beta);

    let sp = glv_decompose(&k);
    let p1 = if sp.k1_neg { affine_neg(&pt, f) } else { pt };
    let phi_p = AffPt {
        x: f.mul(&pt.x, &beta_m),
        y: pt.y,
        inf: false,
    };
    let p2 = if sp.k2_neg {
        affine_neg(&phi_p, f)
    } else {
        phi_p
    };

    let count = 1usize << (w - 2);
    let mut tbl1 = vec![AffPt::default(); count];
    let mut tbl2 = vec![AffPt::default(); count];
    if count == 1 {
        tbl1[0] = p1;
        tbl2[0] = p2;
    } else {
        let d1_j = jac_dbl_a0(&jac_from_affine(&p1, f), f);
        let d1 = jac_to_affine(&d1_j, f);
        let phi_d1 = AffPt {
            x: f.mul(&d1.x, &beta_m),
            y: if sp.k1_neg == sp.k2_neg {
                d1.y
            } else {
                f.neg(&d1.y)
            },
            inf: false,
        };
        let mut j1 = Vec::with_capacity(count);
        let mut j2 = Vec::with_capacity(count);
        j1.push(jac_from_affine(&p1, f));
        j2.push(jac_from_affine(&p2, f));
        for i in 1..count {
            j1.push(jac_madd_a0(&j1[i - 1], &d1, f));
            j2.push(jac_madd_a0(&j2[i - 1], &phi_d1, f));
        }
        let mut zs = Vec::with_capacity(2 * (count - 1));
        for i in 1..count {
            zs.push(j1[i].z);
        }
        for i in 1..count {
            zs.push(j2[i].z);
        }
        let zinvs = f.batch_inv(&zs).unwrap();
        tbl1[0] = p1;
        tbl2[0] = p2;
        for i in 1..count {
            let zi = zinvs[i - 1];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            tbl1[i] = AffPt {
                x: f.mul(&j1[i].x, &zi2),
                y: f.mul(&j1[i].y, &zi3),
                inf: false,
            };
        }
        for i in 1..count {
            let zi = zinvs[(count - 1) + (i - 1)];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            tbl2[i] = AffPt {
                x: f.mul(&j2[i].x, &zi2),
                y: f.mul(&j2[i].y, &zi3),
                inf: false,
            };
        }
    }

    let dig1 = wnaf(sp.k1_abs, w);
    let dig2 = wnaf(sp.k2_abs, w);
    let max_len = dig1.len().max(dig2.len());
    let mut res = jac_inf(f);
    for pos in (0..max_len).rev() {
        res = jac_dbl_a0(&res, f);
        if pos < dig1.len() && dig1[pos] != 0 {
            let d = dig1[pos];
            if d > 0 {
                res = jac_madd_a0(&res, &tbl1[(d >> 1) as usize], f);
            } else {
                let q = &tbl1[((-d) >> 1) as usize];
                res = jac_madd_a0(
                    &res,
                    &AffPt {
                        x: q.x,
                        y: f.neg(&q.y),
                        inf: false,
                    },
                    f,
                );
            }
        }
        if pos < dig2.len() && dig2[pos] != 0 {
            let d = dig2[pos];
            if d > 0 {
                res = jac_madd_a0(&res, &tbl2[(d >> 1) as usize], f);
            } else {
                let q = &tbl2[((-d) >> 1) as usize];
                res = jac_madd_a0(
                    &res,
                    &AffPt {
                        x: q.x,
                        y: f.neg(&q.y),
                        inf: false,
                    },
                    f,
                );
            }
        }
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

pub fn scalar_mul_rcb_binary<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    k_neg: bool,
) -> AffPt {
    let (k, pt) = normalize_scalar_pt(k_in, k_neg, &to_mont_pt(pt_norm, f), f);
    if k.is_zero() || pt.inf {
        return AffPt::default();
    }
    let p_proj = rcb_from_affine(&pt, f);
    let mut res = rcb_inf(f);
    let nbits = k.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = rcb_add_a0(&res, &res, f, 7);
        if k.get_bit(i) != 0 {
            res = rcb_add_a0(&res, &p_proj, f, 7);
        }
        i -= 1;
    }
    to_normal_pt(&rcb_to_affine(&res, f), f)
}

#[inline(never)]
pub fn scalar_mul_rcb_ladder_ct<const C: bool>(
    k: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
) -> AffPt {
    let pt = to_mont_pt(pt_norm, f);
    let mut r0 = rcb_inf(f);
    let mut r1 = rcb_from_affine(&pt, f);
    for i in (0..256).rev() {
        let bit = k.get_bit(i);
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
        let sum = rcb_add_a0(&r0, &r1, f, 7);
        let dbl = rcb_add_a0(&r0, &r0, f, 7);
        r1 = sum;
        r0 = dbl;
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
    }
    to_normal_pt(&rcb_to_affine(&r0, f), f)
}

pub fn scalar_mul_rcb_ladder<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    k_neg: bool,
) -> AffPt {
    let (k, pt) = normalize_scalar_pt(k_in, k_neg, &to_mont_pt(pt_norm, f), f);
    if k.is_zero() || pt.inf {
        return AffPt::default();
    }
    let mut r0 = rcb_inf(f);
    let mut r1 = rcb_from_affine(&pt, f);
    for i in (0..256).rev() {
        let bit = k.get_bit(i);
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
        let sum = rcb_add_a0(&r0, &r1, f, 7);
        let dbl = rcb_add_a0(&r0, &r0, f, 7);
        r1 = sum;
        r0 = dbl;
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
    }
    to_normal_pt(&rcb_to_affine(&r0, f), f)
}

pub struct CombTable {
    pub w: i32,
    pub d: i32,
    pub table_mont: Vec<AffPt>,
}

pub fn build_comb_table<const C: bool>(
    pt_norm: &AffPt,
    w: i32,
    f: &MontField<C>,
) -> CombTable {
    let d = (256 + w - 1) / w;
    let sz = 1usize << w;
    let mut table_mont = vec![AffPt::default(); sz];

    let p_mont = to_mont_pt(pt_norm, f);
    let mut basis = vec![AffPt::default(); w as usize];
    let mut basis_jac = vec![JacPt::default(); w as usize];
    basis_jac[0] = jac_from_affine(&p_mont, f);
    for j in 1..(w as usize) {
        let mut cur = basis_jac[j - 1];
        for _ in 0..d {
            cur = jac_dbl_a0(&cur, f);
        }
        basis_jac[j] = cur;
    }
    if w > 1 {
        let bzs: Vec<U256> = (1..(w as usize)).map(|j| basis_jac[j].z).collect();
        let binvs = f.batch_inv(&bzs).unwrap();
        basis[0] = p_mont;
        for j in 1..(w as usize) {
            let zi = binvs[j - 1];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            basis[j] = AffPt {
                x: f.mul(&basis_jac[j].x, &zi2),
                y: f.mul(&basis_jac[j].y, &zi3),
                inf: false,
            };
        }
    } else {
        basis[0] = p_mont;
    }

    let mut tbl_jac = vec![jac_inf(f); sz];
    for j in 0..(w as usize) {
        let pow2 = 1usize << j;
        tbl_jac[pow2] = jac_from_affine(&basis[j], f);
    }
    for mask in 1..sz {
        if (mask & (mask - 1)) == 0 {
            continue;
        }
        let lsb_idx = mask.trailing_zeros() as usize;
        let prev = mask ^ (1usize << lsb_idx);
        tbl_jac[mask] = jac_madd_a0(&tbl_jac[prev], &basis[lsb_idx], f);
    }

    let mut zs = Vec::with_capacity(sz - 1);
    let mut idxs = Vec::with_capacity(sz - 1);
    for mask in 1..sz {
        if (mask & (mask - 1)) == 0 {
            let j = mask.trailing_zeros() as usize;
            table_mont[mask] = basis[j];
        } else if !tbl_jac[mask].z.is_zero() {
            zs.push(tbl_jac[mask].z);
            idxs.push(mask);
        }
    }
    if !zs.is_empty() {
        let zinvs = f.batch_inv(&zs).unwrap();
        for (i, &m) in idxs.iter().enumerate() {
            let zi = zinvs[i];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            table_mont[m] = AffPt {
                x: f.mul(&tbl_jac[m].x, &zi2),
                y: f.mul(&tbl_jac[m].y, &zi3),
                inf: false,
            };
        }
    }
    CombTable { w, d, table_mont }
}

pub fn scalar_mul_comb_online<const C: bool>(
    k_in: &U256,
    ct: &CombTable,
    f: &MontField<C>,
) -> AffPt {
    let pr = params();
    let k = if *k_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&k_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *k_in
    };
    if k.is_zero() {
        return AffPt::default();
    }
    let mut res = jac_inf(f);
    for i in (0..ct.d).rev() {
        res = jac_dbl_a0(&res, f);
        let mut mask = 0usize;
        for j in 0..ct.w {
            let bit_pos = j * ct.d + i;
            if bit_pos < 256 {
                mask |= (k.get_bit(bit_pos) as usize) << (j as usize);
            }
        }
        if mask != 0 {
            res = jac_madd_a0(&res, &ct.table_mont[mask], f);
        }
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

pub fn double_mul_separate_jac<const C: bool>(
    u1: &U256,
    p_norm: &AffPt,
    u2: &U256,
    q_norm: &AffPt,
    f: &MontField<C>,
) -> AffPt {
    let r1 = scalar_mul_jacobian(u1, p_norm, f, false);
    let r2 = scalar_mul_jacobian(u2, q_norm, f, false);
    to_normal_pt(&affine_add(&to_mont_pt(&r1, f), &to_mont_pt(&r2, f), f), f)
}

pub fn double_mul_separate_wnaf<const C: bool>(
    u1: &U256,
    p_norm: &AffPt,
    u2: &U256,
    q_norm: &AffPt,
    f: &MontField<C>,
    w: i32,
) -> AffPt {
    let r1 = scalar_mul_wnaf(u1, p_norm, f, w, false);
    let r2 = scalar_mul_wnaf(u2, q_norm, f, w, false);
    to_normal_pt(&affine_add(&to_mont_pt(&r1, f), &to_mont_pt(&r2, f), f), f)
}

pub fn double_mul_shamir_basic<const C: bool>(
    u1_in: &U256,
    p_norm: &AffPt,
    u2_in: &U256,
    q_norm: &AffPt,
    f: &MontField<C>,
) -> AffPt {
    let pr = params();
    let u1 = if *u1_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&u1_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *u1_in
    };
    let u2 = if *u2_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&u2_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *u2_in
    };
    let pm = to_mont_pt(p_norm, f);
    let qm = to_mont_pt(q_norm, f);
    if u1.is_zero() || pm.inf {
        return scalar_mul_jacobian(&u2, q_norm, f, false);
    }
    if u2.is_zero() || qm.inf {
        return scalar_mul_jacobian(&u1, p_norm, f, false);
    }

    let sum_pq_j = jac_madd_a0(&jac_from_affine(&pm, f), &qm, f);
    let sum_pq = jac_to_affine(&sum_pq_j, f);

    let max_bits = u1.bit_length().max(u2.bit_length());
    let mut res = jac_inf(f);
    let mut i = max_bits - 1;
    while i >= 0 {
        res = jac_dbl_a0(&res, f);
        let b1 = u1.get_bit(i) != 0;
        let b2 = u2.get_bit(i) != 0;
        if b1 && b2 {
            res = jac_madd_a0(&res, &sum_pq, f);
        } else if b1 {
            res = jac_madd_a0(&res, &pm, f);
        } else if b2 {
            res = jac_madd_a0(&res, &qm, f);
        }
        i -= 1;
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

pub fn double_mul_straus_wnaf<const C: bool>(
    u1_in: &U256,
    p_norm: &AffPt,
    u2_in: &U256,
    q_norm: &AffPt,
    f: &MontField<C>,
    w: i32,
) -> AffPt {
    let pr = params();
    let u1 = if *u1_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&u1_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *u1_in
    };
    let u2 = if *u2_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&u2_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *u2_in
    };
    let pm = to_mont_pt(p_norm, f);
    let qm = to_mont_pt(q_norm, f);
    if u1.is_zero() || pm.inf {
        return scalar_mul_wnaf(&u2, q_norm, f, w, false);
    }
    if u2.is_zero() || qm.inf {
        return scalar_mul_wnaf(&u1, p_norm, f, w, false);
    }

    let count = 1usize << (w - 2);
    let mut tbl1 = vec![AffPt::default(); count];
    let mut tbl2 = vec![AffPt::default(); count];
    if count == 1 {
        tbl1[0] = pm;
        tbl2[0] = qm;
    } else {
        let d1_j = jac_dbl_a0(&jac_from_affine(&pm, f), f);
        let d2_j = jac_dbl_a0(&jac_from_affine(&qm, f), f);
        let dinvs = f.batch_inv(&[d1_j.z, d2_j.z]).unwrap();
        let finish_dbl = |dj: &JacPt, zi: U256| -> AffPt {
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            AffPt {
                x: f.mul(&dj.x, &zi2),
                y: f.mul(&dj.y, &zi3),
                inf: false,
            }
        };
        let d1 = finish_dbl(&d1_j, dinvs[0]);
        let d2 = finish_dbl(&d2_j, dinvs[1]);

        let mut j1 = Vec::with_capacity(count);
        let mut j2 = Vec::with_capacity(count);
        j1.push(jac_from_affine(&pm, f));
        j2.push(jac_from_affine(&qm, f));
        for i in 1..count {
            j1.push(jac_madd_a0(&j1[i - 1], &d1, f));
            j2.push(jac_madd_a0(&j2[i - 1], &d2, f));
        }
        let mut zs = Vec::with_capacity(2 * (count - 1));
        for i in 1..count {
            zs.push(j1[i].z);
        }
        for i in 1..count {
            zs.push(j2[i].z);
        }
        let zinvs = f.batch_inv(&zs).unwrap();
        tbl1[0] = pm;
        tbl2[0] = qm;
        for i in 1..count {
            let zi = zinvs[i - 1];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            tbl1[i] = AffPt {
                x: f.mul(&j1[i].x, &zi2),
                y: f.mul(&j1[i].y, &zi3),
                inf: false,
            };
        }
        for i in 1..count {
            let zi = zinvs[(count - 1) + (i - 1)];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            tbl2[i] = AffPt {
                x: f.mul(&j2[i].x, &zi2),
                y: f.mul(&j2[i].y, &zi3),
                inf: false,
            };
        }
    }

    let dig1 = wnaf(u1, w);
    let dig2 = wnaf(u2, w);
    let max_len = dig1.len().max(dig2.len());
    let mut res = jac_inf(f);
    for pos in (0..max_len).rev() {
        res = jac_dbl_a0(&res, f);
        if pos < dig1.len() && dig1[pos] != 0 {
            let d = dig1[pos];
            if d > 0 {
                res = jac_madd_a0(&res, &tbl1[(d >> 1) as usize], f);
            } else {
                let q = &tbl1[((-d) >> 1) as usize];
                res = jac_madd_a0(
                    &res,
                    &AffPt {
                        x: q.x,
                        y: f.neg(&q.y),
                        inf: false,
                    },
                    f,
                );
            }
        }
        if pos < dig2.len() && dig2[pos] != 0 {
            let d = dig2[pos];
            if d > 0 {
                res = jac_madd_a0(&res, &tbl2[(d >> 1) as usize], f);
            } else {
                let q = &tbl2[((-d) >> 1) as usize];
                res = jac_madd_a0(
                    &res,
                    &AffPt {
                        x: q.x,
                        y: f.neg(&q.y),
                        inf: false,
                    },
                    f,
                );
            }
        }
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

#[derive(Clone, Copy, Default, Debug)]
pub struct ECDSASig {
    pub r: U256,
    pub s: U256,
}

pub fn ecdh_secp256k1<const C: bool>(
    priv_d: &U256,
    peer_pub_norm: &AffPt,
    f: &MontField<C>,
) -> Result<U256, &'static str> {
    if peer_pub_norm.inf || !is_on_curve_norm(peer_pub_norm, f, 7) {
        return Err("ECDH secp256k1: invalid curve point");
    }
    let shared = scalar_mul_rcb_ladder(priv_d, peer_pub_norm, f, false);
    if shared.inf {
        return Err("ECDH secp256k1: point at infinity");
    }
    Ok(shared.x)
}

pub fn ecdsa_sign_secp256k1<const C: bool>(
    priv_d: &U256,
    msg: &[u8],
    g_comb: &CombTable,
    f: &MontField<C>,
) -> ECDSASig {
    let pr = params();
    let h1 = sha256(msg);
    let mut z = U256::from_be_bytes(&h1);
    if z >= pr.n {
        let (tmp, _) = sub256(&z, &pr.n);
        z = tmp;
    }
    let k = rfc6979_generate_k_sha256(priv_d, &h1, &pr.n);
    let r_pt = scalar_mul_comb_online(&k, g_comb, f);
    let r = if r_pt.x >= pr.n {
        sub_mod_u256(&r_pt.x, &pr.n, &pr.n)
    } else {
        r_pt.x
    };
    let k_inv = inv_mod_prime_u256(&k, &pr.n);
    let rd = mul_mod_u256(&r, priv_d, &pr.n);
    let sum = add_mod_u256(&z, &rd, &pr.n);
    let s = mul_mod_u256(&k_inv, &sum, &pr.n);
    ECDSASig { r, s }
}

pub fn ecdsa_verify_secp256k1<const C: bool>(
    pub_norm: &AffPt,
    msg: &[u8],
    sig: &ECDSASig,
    f: &MontField<C>,
    use_straus: bool,
) -> bool {
    let pr = params();
    if pub_norm.inf || !is_on_curve_norm(pub_norm, f, 7) {
        return false;
    }
    if sig.r.is_zero() || sig.r >= pr.n || sig.s.is_zero() || sig.s >= pr.n {
        return false;
    }
    let h1 = sha256(msg);
    let mut z = U256::from_be_bytes(&h1);
    if z >= pr.n {
        let (tmp, _) = sub256(&z, &pr.n);
        z = tmp;
    }
    let w = inv_mod_prime_u256(&sig.s, &pr.n);
    let u1 = mul_mod_u256(&z, &w, &pr.n);
    let u2 = mul_mod_u256(&sig.r, &w, &pr.n);
    let pt = if use_straus {
        double_mul_straus_wnaf(&u1, &pr.g_norm, &u2, pub_norm, f, 4)
    } else {
        double_mul_separate_wnaf(&u1, &pr.g_norm, &u2, pub_norm, f, 4)
    };
    if pt.inf {
        return false;
    }
    let v = if pt.x >= pr.n {
        sub_mod_u256(&pt.x, &pr.n, &pr.n)
    } else {
        pt.x
    };
    v == sig.r
}
