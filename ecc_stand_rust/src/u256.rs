use core::cmp::Ordering;
use core::hint::black_box;

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct U256 {
    pub d: [u64; 4],
}

impl Ord for U256 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..4).rev() {
            if self.d[i] < other.d[i] {
                return Ordering::Less;
            }
            if self.d[i] > other.d[i] {
                return Ordering::Greater;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U256 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl U256 {
    pub const ZERO: U256 = U256 { d: [0, 0, 0, 0] };
    pub const ONE: U256 = U256 { d: [1, 0, 0, 0] };

    #[inline]
    pub const fn new(d: [u64; 4]) -> Self {
        Self { d }
    }

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self { d: [v, 0, 0, 0] }
    }

    pub fn from_hex(raw: &str) -> Self {
        let s = raw
            .strip_prefix("0x")
            .or_else(|| raw.strip_prefix("0X"))
            .unwrap_or(raw);
        if s.is_empty() {
            return Self::ZERO;
        }
        assert!(s.len() <= 64, "Hex string too long for U256: {raw}");
        let mut padded = vec![b'0'; 64 - s.len()];
        padded.extend_from_slice(s.as_bytes());
        let mut out = [0u64; 4];
        for limb in 0..4 {
            let pos = 64 - (limb + 1) * 16;
            let mut val = 0u64;
            for i in 0..16 {
                let c = padded[pos + i];
                let nib = match c {
                    b'0'..=b'9' => (c - b'0') as u64,
                    b'a'..=b'f' => (c - b'a' + 10) as u64,
                    b'A'..=b'F' => (c - b'A' + 10) as u64,
                    _ => panic!("Invalid hex char in U256: {raw}"),
                };
                val = (val << 4) | nib;
            }
            out[limb] = val;
        }
        Self { d: out }
    }

    pub fn from_be_bytes(bytes32: &[u8]) -> Self {
        assert!(bytes32.len() >= 32);
        let mut out = [0u64; 4];
        for limb in 0..4 {
            let off = (3 - limb) * 8;
            let mut v = 0u64;
            for j in 0..8 {
                v = (v << 8) | (bytes32[off + j] as u64);
            }
            out[limb] = v;
        }
        Self { d: out }
    }

    pub fn from_le_bytes(bytes32: &[u8]) -> Self {
        assert!(bytes32.len() >= 32);
        let mut out = [0u64; 4];
        for limb in 0..4 {
            let off = limb * 8;
            let mut v = 0u64;
            for j in (0..8).rev() {
                v = (v << 8) | (bytes32[off + j] as u64);
            }
            out[limb] = v;
        }
        Self { d: out }
    }

    pub fn to_be_bytes(&self, out32: &mut [u8; 32]) {
        for limb in 0..4 {
            let off = (3 - limb) * 8;
            let mut v = self.d[limb];
            for j in (0..8).rev() {
                out32[off + j] = (v & 0xFF) as u8;
                v >>= 8;
            }
        }
    }

    pub fn to_le_bytes(&self, out32: &mut [u8; 32]) {
        for limb in 0..4 {
            let off = limb * 8;
            let mut v = self.d[limb];
            for j in 0..8 {
                out32[off + j] = (v & 0xFF) as u8;
                v >>= 8;
            }
        }
    }

    pub fn to_hex(&self) -> String {
        let mut s = String::from("0x");
        let mut started = false;
        for limb in (0..4).rev() {
            if !started {
                if self.d[limb] == 0 && limb > 0 {
                    continue;
                }
                use core::fmt::Write;
                let _ = write!(&mut s, "{:x}", self.d[limb]);
                started = true;
            } else {
                use core::fmt::Write;
                let _ = write!(&mut s, "{:016x}", self.d[limb]);
            }
        }
        s
    }

    #[inline]
    pub const fn is_zero(&self) -> bool {
        (self.d[0] | self.d[1] | self.d[2] | self.d[3]) == 0
    }

    #[inline]
    pub const fn is_odd(&self) -> bool {
        (self.d[0] & 1) != 0
    }

    #[inline]
    pub const fn get_bit(&self, i: i32) -> u64 {
        if i < 0 || i >= 256 {
            return 0;
        }
        let ui = i as usize;
        (self.d[ui >> 6] >> (ui & 63)) & 1
    }

    #[inline]
    pub const fn bit_length(&self) -> i32 {
        let mut i = 3i32;
        while i >= 0 {
            let v = self.d[i as usize];
            if v != 0 {
                return i * 64 + (64 - v.leading_zeros() as i32);
            }
            i -= 1;
        }
        0
    }

    #[allow(dead_code)]
    #[inline]
    pub const fn popcount(&self) -> u32 {
        self.d[0].count_ones()
            + self.d[1].count_ones()
            + self.d[2].count_ones()
            + self.d[3].count_ones()
    }

    #[inline]
    pub fn shr1(&mut self) {
        self.d[0] = (self.d[0] >> 1) | (self.d[1] << 63);
        self.d[1] = (self.d[1] >> 1) | (self.d[2] << 63);
        self.d[2] = (self.d[2] >> 1) | (self.d[3] << 63);
        self.d[3] >>= 1;
    }
}

#[inline(always)]
pub fn ct_value_barrier(v: u64) -> u64 {
    black_box(v)
}

#[inline(always)]
pub fn ct_is_zero_u256(a: &U256) -> u64 {
    let v = a.d[0] | a.d[1] | a.d[2] | a.d[3];
    ct_value_barrier(((!v & v.wrapping_sub(1)) >> 63) & 1)
}

#[allow(dead_code)]
#[inline(always)]
pub fn ct_eq_u256(a: &U256, b: &U256) -> u64 {
    let diff = (a.d[0] ^ b.d[0])
        | (a.d[1] ^ b.d[1])
        | (a.d[2] ^ b.d[2])
        | (a.d[3] ^ b.d[3]);
    ct_value_barrier(((!diff & diff.wrapping_sub(1)) >> 63) & 1)
}

#[inline(always)]
pub fn ct_select(a: &U256, b: &U256, pick_b: u64) -> U256 {
    let mask = ct_value_barrier(0u64.wrapping_sub(ct_value_barrier(pick_b & 1)));
    U256 {
        d: [
            a.d[0] ^ (mask & (a.d[0] ^ b.d[0])),
            a.d[1] ^ (mask & (a.d[1] ^ b.d[1])),
            a.d[2] ^ (mask & (a.d[2] ^ b.d[2])),
            a.d[3] ^ (mask & (a.d[3] ^ b.d[3])),
        ],
    }
}

#[inline(always)]
pub fn ct_cswap(a: &mut U256, b: &mut U256, swap: u64) {
    let mask = ct_value_barrier(0u64.wrapping_sub(ct_value_barrier(swap & 1)));
    for i in 0..4 {
        let delta = mask & (a.d[i] ^ b.d[i]);
        a.d[i] ^= delta;
        b.d[i] ^= delta;
    }
}

#[inline(always)]
pub fn add256(a: &U256, b: &U256) -> (U256, u64) {
    let s0 = (a.d[0] as u128) + (b.d[0] as u128);
    let s1 = (a.d[1] as u128) + (b.d[1] as u128) + (s0 >> 64);
    let s2 = (a.d[2] as u128) + (b.d[2] as u128) + (s1 >> 64);
    let s3 = (a.d[3] as u128) + (b.d[3] as u128) + (s2 >> 64);
    (
        U256 {
            d: [s0 as u64, s1 as u64, s2 as u64, s3 as u64],
        },
        (s3 >> 64) as u64,
    )
}

#[inline(always)]
pub fn sub256(a: &U256, b: &U256) -> (U256, u64) {
    let mut out = [0u64; 4];
    let mut br = 0u64;
    for i in 0..4 {
        let d = (a.d[i] as u128)
            .wrapping_sub(b.d[i] as u128)
            .wrapping_sub(br as u128);
        out[i] = d as u64;
        br = ((d >> 127) & 1) as u64;
    }
    (U256 { d: out }, br)
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct U512 {
    pub d: [u64; 8],
}

impl U512 {
    #[inline]
    pub const fn get_bit(&self, i: i32) -> u64 {
        if i < 0 || i >= 512 {
            return 0;
        }
        let ui = i as usize;
        (self.d[ui >> 6] >> (ui & 63)) & 1
    }

    #[inline]
    pub fn set_bit(&mut self, i: i32) {
        let ui = i as usize;
        self.d[ui >> 6] |= 1u64 << (ui & 63);
    }

    #[inline]
    pub fn cmp_u512(&self, other: &Self) -> Ordering {
        for i in (0..8).rev() {
            if self.d[i] < other.d[i] {
                return Ordering::Less;
            }
            if self.d[i] > other.d[i] {
                return Ordering::Greater;
            }
        }
        Ordering::Equal
    }

    #[inline]
    pub fn shl1(&mut self) {
        let mut c = 0u64;
        for i in 0..8 {
            let nc = self.d[i] >> 63;
            self.d[i] = (self.d[i] << 1) | c;
            c = nc;
        }
    }

    #[inline]
    pub const fn low256(&self) -> U256 {
        U256 {
            d: [self.d[0], self.d[1], self.d[2], self.d[3]],
        }
    }
}

#[inline]
pub fn mul_u256(a: &U256, b: &U256) -> U512 {
    let mut out = U512::default();
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let p = (out.d[i + j] as u128) + (a.d[i] as u128) * (b.d[j] as u128) + carry;
            out.d[i + j] = p as u64;
            carry = p >> 64;
        }
        out.d[i + 4] = out.d[i + 4].wrapping_add(carry as u64);
    }
    out
}

#[inline]
pub fn add512(a: &U512, b: &U512) -> (U512, u64) {
    let mut out = U512::default();
    let mut carry = 0u128;
    for i in 0..8 {
        let s = (a.d[i] as u128) + (b.d[i] as u128) + carry;
        out.d[i] = s as u64;
        carry = s >> 64;
    }
    (out, carry as u64)
}

#[inline]
pub fn sub512(a: &U512, b: &U512) -> (U512, u64) {
    let mut out = U512::default();
    let mut borrow = 0u64;
    for i in 0..8 {
        let ai = a.d[i];
        let bi = b.d[i];
        let tmp = ai.wrapping_sub(bi);
        let b1 = if ai < bi { 1u64 } else { 0u64 };
        let res = tmp.wrapping_sub(borrow);
        let b2 = if tmp < borrow { 1u64 } else { 0u64 };
        out.d[i] = res;
        borrow = b1 | b2;
    }
    (out, borrow)
}

pub fn div_u512_u256(num: &U512, den: &U256) -> (U512, U256) {
    assert!(!den.is_zero(), "Division by zero");
    let mut q = U512::default();
    let mut rem = U512::default();
    let mut den512 = U512::default();
    den512.d[..4].copy_from_slice(&den.d);
    let mut top_bit = 511i32;
    while top_bit >= 0 && num.get_bit(top_bit) == 0 {
        top_bit -= 1;
    }
    let mut i = top_bit;
    while i >= 0 {
        rem.shl1();
        rem.d[0] |= num.get_bit(i);
        if rem.cmp_u512(&den512) != Ordering::Less {
            let (tmp, _) = sub512(&rem, &den512);
            rem = tmp;
            q.set_bit(i);
        }
        i -= 1;
    }
    (q, rem.low256())
}

#[inline]
pub fn mod_reduce_512(x: &U512, m: &U256) -> U256 {
    let (_, r) = div_u512_u256(x, m);
    r
}

#[inline]
pub fn mul_mod_u256(a: &U256, b: &U256, m: &U256) -> U256 {
    let prod = mul_u256(a, b);
    let (_, r) = div_u512_u256(&prod, m);
    r
}

#[inline]
pub fn add_mod_u256(a: &U256, b: &U256, m: &U256) -> U256 {
    let (s, c) = add256(a, b);
    let (d, br) = sub256(&s, m);
    ct_select(&s, &d, c | (1 - br))
}

#[inline]
pub fn sub_mod_u256(a: &U256, b: &U256, m: &U256) -> U256 {
    let (d, br) = sub256(a, b);
    let (s, _) = add256(&d, m);
    ct_select(&d, &s, br)
}

#[inline]
pub fn neg_mod_u256(a: &U256, m: &U256) -> U256 {
    sub_mod_u256(&U256::ZERO, a, m)
}

pub fn pow_mod_u256(base: &U256, exp: &U256, m: &U256) -> U256 {
    let mut res = U256::ONE;
    let nbits = exp.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = mul_mod_u256(&res, &res, m);
        if exp.get_bit(i) != 0 {
            res = mul_mod_u256(&res, base, m);
        }
        i -= 1;
    }
    res
}

pub fn inv_mod_prime_u256(a: &U256, p: &U256) -> U256 {
    assert!(p.is_odd() && *p >= U256::from_u64(3), "Modulus must be odd >= 3");
    let mut u = if *a >= *p {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&a.d);
        mod_reduce_512(&x512, p)
    } else {
        *a
    };
    assert!(!u.is_zero(), "Zero has no modular inverse");
    let mut v = *p;
    let mut x1 = U256::ONE;
    let mut x2 = U256::ZERO;
    let mut p_plus_1_half = *p;
    p_plus_1_half.shr1();
    let (p_plus_1_half, _) = add256(&p_plus_1_half, &U256::ONE);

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
            x1 = sub_mod_u256(&x1, &x2, p);
        } else {
            let (d, _) = sub256(&v, &u);
            v = d;
            x2 = sub_mod_u256(&x2, &x1, p);
        }
    }
    if u == U256::ONE { x1 } else { x2 }
}
