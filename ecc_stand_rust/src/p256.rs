use std::sync::OnceLock;

use crate::hash::{rfc6979_generate_k_sha256, sha256};
use crate::montgomery::{CurveTag, MontField};
use crate::secp256k1::wnaf;
use crate::u256::{
    add_mod_u256, inv_mod_prime_u256, mod_reduce_512, mul_mod_u256, sub256, sub_mod_u256, U256,
    U512,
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

#[allow(dead_code)]
pub struct Params {
    pub p: U256,
    pub a: U256,
    pub b: U256,
    pub n: U256,
    pub gx: U256,
    pub gy: U256,
    pub b3_mont: U256,
    pub g_norm: AffPt,
}

pub fn params() -> &'static Params {
    static PARAMS: OnceLock<Params> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let p = U256::from_hex("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff");
        let a = U256::from_hex("ffffffff00000001000000000000000000000000fffffffffffffffffffffffc");
        let b = U256::from_hex("5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b");
        let n = U256::from_hex("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551");
        let gx = U256::from_hex("6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296");
        let gy = U256::from_hex("4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5");
        let f = MontField::<false>::new(p, CurveTag::P256);
        let b3 = add_mod_u256(&add_mod_u256(&b, &b, &p), &b, &p);
        let b3_mont = f.to_mont(&b3);
        let g_norm = AffPt { x: gx, y: gy, inf: false };
        Params {
            p,
            a,
            b,
            n,
            gx,
            gy,
            b3_mont,
            g_norm,
        }
    })
}

pub fn is_on_curve_norm<const C: bool>(pt: &AffPt, f: &MontField<C>) -> bool {
    if pt.inf {
        return true;
    }
    let pr = params();
    if pt.x >= f.p || pt.y >= f.p {
        return false;
    }
    let x = f.to_mont(&pt.x);
    let y = f.to_mont(&pt.y);
    let a = f.to_mont(&pr.a);
    let b = f.to_mont(&pr.b);
    let y2 = f.mont_mul_raw(&y, &y);
    let x2 = f.mont_mul_raw(&x, &x);
    let x3 = f.mont_mul_raw(&x2, &x);
    let ax = f.mont_mul_raw(&a, &x);
    let rhs = add_mod_u256(
        &add_mod_u256(&f.to_normal(&x3), &f.to_normal(&ax), &f.p),
        &f.to_normal(&b),
        &f.p,
    );
    f.to_normal(&y2) == rhs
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

pub fn affine_add<const C: bool>(p1: &AffPt, p2: &AffPt, f: &MontField<C>) -> AffPt {
    if p1.inf {
        return *p2;
    }
    if p2.inf {
        return *p1;
    }
    let pr = params();
    let a_m = f.to_mont(&pr.a);
    if p1.x == p2.x {
        if f.add(&p1.y, &p2.y).is_zero() || p1.y.is_zero() {
            return AffPt::default();
        }
        let num = f.add(&f.const_mul(&f.sqr(&p1.x), 3), &a_m);
        let den = f.const_mul(&p1.y, 2);
        let lam = f.mul(&num, &f.inv(&den));
        let x3 = f.sub(&f.sub(&f.sqr(&lam), &p1.x), &p1.x);
        let y3 = f.sub(&f.mul(&lam, &f.sub(&p1.x, &x3)), &p1.y);
        return AffPt { x: x3, y: y3, inf: false };
    }
    let lam = f.mul(&f.sub(&p2.y, &p1.y), &f.inv(&f.sub(&p2.x, &p1.x)));
    let x3 = f.sub(&f.sub(&f.sqr(&lam), &p1.x), &p2.x);
    let y3 = f.sub(&f.mul(&lam, &f.sub(&p1.x, &x3)), &p1.y);
    AffPt { x: x3, y: y3, inf: false }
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

pub fn jac_dbl_am3<const C: bool>(pt: &JacPt, f: &MontField<C>) -> JacPt {
    if pt.z.is_zero() || pt.y.is_zero() {
        return jac_inf(f);
    }
    let delta = f.sqr(&pt.z);
    let gamma = f.sqr(&pt.y);
    let beta = f.mul(&pt.x, &gamma);
    let alpha = f.const_mul(&f.mul(&f.sub(&pt.x, &delta), &f.add(&pt.x, &delta)), 3);
    let x3 = f.sub(&f.sqr(&alpha), &f.const_mul(&beta, 8));
    let z3 = f.sub(&f.sub(&f.sqr(&f.add(&pt.y, &pt.z)), &gamma), &delta);
    let y3 = f.sub(
        &f.mul(&alpha, &f.sub(&f.const_mul(&beta, 4), &x3)),
        &f.const_mul(&f.sqr(&gamma), 8),
    );
    JacPt { x: x3, y: y3, z: z3 }
}

pub fn jac_madd<const C: bool>(p1: &JacPt, p2_aff: &AffPt, f: &MontField<C>) -> JacPt {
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
            return jac_dbl_am3(p1, f);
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
pub fn rcb_add_am3<const C: bool>(
    q: &RcbPt,
    r: &RcbPt,
    b3_m: &U256,
    f: &MontField<C>,
) -> RcbPt {
    let u = f.mul(&q.x, &r.x);
    let v = f.mul(&q.y, &r.y);
    let w = f.mul(&q.z, &r.z);
    let rr = f.sub(&f.sub(&f.mul(&f.add(&q.x, &q.y), &f.add(&r.x, &r.y)), &u), &v);
    let s = f.sub(&f.sub(&f.mul(&f.add(&q.x, &q.z), &f.add(&r.x, &r.z)), &u), &w);
    let t = f.sub(&f.sub(&f.mul(&f.add(&q.y, &q.z), &f.add(&r.y, &r.z)), &v), &w);
    let b3w = f.const_mul_mont(&w, b3_m);
    let b3s = f.const_mul_mont(&s, b3_m);
    let neg3s = f.neg(&f.const_mul(&s, 3));
    let h = f.add(&neg3s, &b3w);
    let ff = f.sub(&v, &h);
    let gg = f.add(&v, &h);
    let w3 = f.const_mul(&w, 3);
    let j = f.sub(&f.const_mul(&u, 3), &w3);
    let ell = f.sub(&b3s, &f.const_mul(&f.add(&u, &w3), 3));
    RcbPt {
        x: f.sub(&f.mul(&rr, &ff), &f.mul(&t, &ell)),
        y: f.add(&f.mul(&ff, &gg), &f.mul(&j, &ell)),
        z: f.add(&f.mul(&t, &gg), &f.mul(&rr, &j)),
    }
}

pub fn scalar_mul_jacobian<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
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
    if k.is_zero() || pt_norm.inf {
        return AffPt::default();
    }
    let pt = to_mont_pt(pt_norm, f);
    let mut res = jac_inf(f);
    let nbits = k.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = jac_dbl_am3(&res, f);
        if k.get_bit(i) != 0 {
            res = jac_madd(&res, &pt, f);
        }
        i -= 1;
    }
    to_normal_pt(&jac_to_affine(&res, f), f)
}

pub fn scalar_mul_wnaf<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
    f: &MontField<C>,
    w: i32,
) -> AffPt {
    let pr = params();
    let k = if *k_in >= pr.n {
        let mut x512 = U512::default();
        x512.d[..4].copy_from_slice(&k_in.d);
        mod_reduce_512(&x512, &pr.n)
    } else {
        *k_in
    };
    if k.is_zero() || pt_norm.inf {
        return AffPt::default();
    }
    let pt = to_mont_pt(pt_norm, f);
    let count = 1usize << (w - 2);
    let mut tbl = Vec::with_capacity(count);
    if count == 1 {
        tbl.push(pt);
    } else {
        let p2_j = jac_dbl_am3(&jac_from_affine(&pt, f), f);
        let p2_a = jac_to_affine(&p2_j, f);
        let mut jpts = Vec::with_capacity(count);
        jpts.push(jac_from_affine(&pt, f));
        for _ in 1..count {
            let next = jac_madd(jpts.last().unwrap(), &p2_a, f);
            jpts.push(next);
        }
        let zs: Vec<U256> = jpts[1..].iter().map(|p| p.z).collect();
        let zinvs = f.batch_inv(&zs).unwrap();
        tbl.push(pt);
        for i in 1..count {
            let zi = zinvs[i - 1];
            let zi2 = f.sqr(&zi);
            let zi3 = f.mul(&zi2, &zi);
            tbl.push(AffPt {
                x: f.mul(&jpts[i].x, &zi2),
                y: f.mul(&jpts[i].y, &zi3),
                inf: false,
            });
        }
    }
    let digits = wnaf(k, w);
    let mut res = jac_inf(f);
    for &d in digits.iter().rev() {
        res = jac_dbl_am3(&res, f);
        if d > 0 {
            res = jac_madd(&res, &tbl[(d >> 1) as usize], f);
        } else if d < 0 {
            let q = &tbl[((-d) >> 1) as usize];
            res = jac_madd(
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

pub fn scalar_mul_rcb_binary<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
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
    if k.is_zero() || pt_norm.inf {
        return AffPt::default();
    }
    let b3_m = f.to_mont(&add_mod_u256(&add_mod_u256(&pr.b, &pr.b, &f.p), &pr.b, &f.p));
    let p_proj = rcb_from_affine(&to_mont_pt(pt_norm, f), f);
    let mut res = rcb_inf(f);
    let nbits = k.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = rcb_add_am3(&res, &res, &b3_m, f);
        if k.get_bit(i) != 0 {
            res = rcb_add_am3(&res, &p_proj, &b3_m, f);
        }
        i -= 1;
    }
    to_normal_pt(&rcb_to_affine(&res, f), f)
}

pub fn scalar_mul_rcb_ladder<const C: bool>(
    k_in: &U256,
    pt_norm: &AffPt,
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
    if k.is_zero() || pt_norm.inf {
        return AffPt::default();
    }
    let b3_m = f.to_mont(&add_mod_u256(&add_mod_u256(&pr.b, &pr.b, &f.p), &pr.b, &f.p));
    let mut r0 = rcb_inf(f);
    let mut r1 = rcb_from_affine(&to_mont_pt(pt_norm, f), f);
    for i in (0..256).rev() {
        let bit = k.get_bit(i);
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
        let sum = rcb_add_am3(&r0, &r1, &b3_m, f);
        let dbl = rcb_add_am3(&r0, &r0, &b3_m, f);
        r1 = sum;
        r0 = dbl;
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
    }
    to_normal_pt(&rcb_to_affine(&r0, f), f)
}

pub fn double_mul_separate_wnaf<const C: bool>(
    u1: &U256,
    p_norm: &AffPt,
    u2: &U256,
    q_norm: &AffPt,
    f: &MontField<C>,
    w: i32,
) -> AffPt {
    let r1 = scalar_mul_wnaf(u1, p_norm, f, w);
    let r2 = scalar_mul_wnaf(u2, q_norm, f, w);
    to_normal_pt(&affine_add(&to_mont_pt(&r1, f), &to_mont_pt(&r2, f), f), f)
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
        return scalar_mul_wnaf(&u2, q_norm, f, w);
    }
    if u2.is_zero() || qm.inf {
        return scalar_mul_wnaf(&u1, p_norm, f, w);
    }

    let count = 1usize << (w - 2);
    let mut tbl1 = vec![AffPt::default(); count];
    let mut tbl2 = vec![AffPt::default(); count];
    if count == 1 {
        tbl1[0] = pm;
        tbl2[0] = qm;
    } else {
        let d1_j = jac_dbl_am3(&jac_from_affine(&pm, f), f);
        let d2_j = jac_dbl_am3(&jac_from_affine(&qm, f), f);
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
            j1.push(jac_madd(&j1[i - 1], &d1, f));
            j2.push(jac_madd(&j2[i - 1], &d2, f));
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
        res = jac_dbl_am3(&res, f);
        if pos < dig1.len() && dig1[pos] != 0 {
            let d = dig1[pos];
            if d > 0 {
                res = jac_madd(&res, &tbl1[(d >> 1) as usize], f);
            } else {
                let q = &tbl1[((-d) >> 1) as usize];
                res = jac_madd(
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
                res = jac_madd(&res, &tbl2[(d >> 1) as usize], f);
            } else {
                let q = &tbl2[((-d) >> 1) as usize];
                res = jac_madd(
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
    pub k_used: U256,
}

pub fn ecdsa_sign_p256<const C: bool>(
    priv_d: &U256,
    msg: &[u8],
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
    let r_pt = scalar_mul_wnaf(&k, &pr.g_norm, f, 4);
    let r = if r_pt.x >= pr.n {
        sub_mod_u256(&r_pt.x, &pr.n, &pr.n)
    } else {
        r_pt.x
    };
    let k_inv = inv_mod_prime_u256(&k, &pr.n);
    let rd = mul_mod_u256(&r, priv_d, &pr.n);
    let sum = add_mod_u256(&z, &rd, &pr.n);
    let s = mul_mod_u256(&k_inv, &sum, &pr.n);
    ECDSASig { r, s, k_used: k }
}

pub fn ecdsa_verify_p256<const C: bool>(
    pub_norm: &AffPt,
    msg: &[u8],
    sig: &ECDSASig,
    f: &MontField<C>,
    use_straus: bool,
) -> bool {
    let pr = params();
    if pub_norm.inf || !is_on_curve_norm(pub_norm, f) {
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
