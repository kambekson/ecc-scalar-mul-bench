use std::sync::OnceLock;

use crate::hash::sha512;
use crate::montgomery::{CurveTag, MontField};
use crate::secp256k1::wnaf as ed_wnaf;
use crate::u256::{
    add_mod_u256, mod_reduce_512, mul_mod_u256, neg_mod_u256, pow_mod_u256, sub256, U256, U512,
};

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct EdAffPt {
    pub x: U256,
    pub y: U256,
}

#[derive(Clone, Copy, Default, Debug)]
pub struct EdExtPt {
    pub x: U256,
    pub y: U256,
    pub z: U256,
    pub t: U256,
}

#[allow(dead_code)]
pub struct Params {
    pub p: U256,
    pub l: U256,
    pub d: U256,
    pub bx: U256,
    pub by: U256,
    pub sqrt_m1: U256,
    pub p_minus_5_div_8: U256,
    pub a24_mont: U256,
    pub d_mont: U256,
    pub k2d_mont: U256,
    pub b_norm: EdAffPt,
    pub b_ext_mont: EdExtPt,
}

pub fn params() -> &'static Params {
    static PARAMS: OnceLock<Params> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let p = U256::from_hex("7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed");
        let l = U256::from_hex("1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed");
        let d = U256::from_hex("52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3");
        let bx = U256::from_hex("216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a");
        let by = U256::from_hex("6666666666666666666666666666666666666666666666666666666666666658");
        let p_minus_5_div_8 =
            U256::from_hex("0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd");
        let pm1_div4 =
            U256::from_hex("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb");
        let sqrt_m1 = pow_mod_u256(&U256::from_u64(2), &pm1_div4, &p);

        let f = MontField::<false>::new(p, CurveTag::Curve25519);
        let a24_mont = f.to_mont(&U256::from_u64(121665));
        let d_mont = f.to_mont(&d);
        let k2d_mont = f.to_mont(&add_mod_u256(&d, &d, &p));
        let b_norm = EdAffPt { x: bx, y: by };
        let bxm = f.to_mont(&bx);
        let bym = f.to_mont(&by);
        let b_ext_mont = EdExtPt {
            x: bxm,
            y: bym,
            z: f.one(),
            t: f.mont_mul_raw(&bxm, &bym),
        };
        Params {
            p,
            l,
            d,
            bx,
            by,
            sqrt_m1,
            p_minus_5_div_8,
            a24_mont,
            d_mont,
            k2d_mont,
            b_norm,
            b_ext_mont,
        }
    })
}

pub fn decode_u_coordinate(u_bytes: &[u8; 32], p: &U256) -> U256 {
    let mut tmp = *u_bytes;
    tmp[31] &= 0x7F;
    let mut u = U256::from_le_bytes(&tmp);
    while u >= *p {
        let (diff, _) = sub256(&u, p);
        u = diff;
    }
    u
}

pub fn decode_scalar_25519(k_bytes: &[u8; 32]) -> U256 {
    let mut tmp = *k_bytes;
    tmp[0] &= 248;
    tmp[31] &= 127;
    tmp[31] |= 64;
    U256::from_le_bytes(&tmp)
}

#[inline(never)]
pub fn x25519_ladder_raw<const C: bool>(
    k_scalar: &U256,
    u_norm: &U256,
    f: &MontField<C>,
) -> U256 {
    let a24_m = f.to_mont(&U256::from_u64(121665));
    let x_1 = f.to_mont(u_norm);
    let mut x_2 = f.one();
    let mut z_2 = f.zero();
    let mut x_3 = x_1;
    let mut z_3 = f.one();
    let mut swap = 0u64;

    for t in (0..255).rev() {
        let k_t = k_scalar.get_bit(t);
        swap ^= k_t;
        f.cswap(&mut x_2, &mut x_3, swap);
        f.cswap(&mut z_2, &mut z_3, swap);
        swap = k_t;

        let a = f.add(&x_2, &z_2);
        let aa = f.sqr(&a);
        let b = f.sub(&x_2, &z_2);
        let bb = f.sqr(&b);
        let e = f.sub(&aa, &bb);
        let c = f.add(&x_3, &z_3);
        let d = f.sub(&x_3, &z_3);
        let da = f.mul(&d, &a);
        let cb = f.mul(&c, &b);
        x_3 = f.sqr(&f.add(&da, &cb));
        z_3 = f.mul(&x_1, &f.sqr(&f.sub(&da, &cb)));
        x_2 = f.mul(&aa, &bb);
        z_2 = f.mul(&e, &f.add(&aa, &f.const_mul_mont(&e, &a24_m)));
    }
    f.cswap(&mut x_2, &mut x_3, swap);
    f.cswap(&mut z_2, &mut z_3, swap);

    let res_m = f.mul(&x_2, &f.inv_ct_safe(&z_2));
    f.to_normal(&res_m)
}

pub fn x25519<const C: bool>(k_bytes: &[u8; 32], u_bytes: &[u8; 32], f: &MontField<C>) -> [u8; 32] {
    let k = decode_scalar_25519(k_bytes);
    let u = decode_u_coordinate(u_bytes, &f.p);
    let out_u = x25519_ladder_raw(&k, &u, f);
    let mut res = [0u8; 32];
    out_u.to_le_bytes(&mut res);
    res
}

#[inline]
pub fn ed_inf<const C: bool>(f: &MontField<C>) -> EdExtPt {
    EdExtPt {
        x: f.zero(),
        y: f.one(),
        z: f.one(),
        t: f.zero(),
    }
}

#[inline]
pub fn ed_from_affine<const C: bool>(pt_norm: &EdAffPt, f: &MontField<C>) -> EdExtPt {
    let xm = f.to_mont(&pt_norm.x);
    let ym = f.to_mont(&pt_norm.y);
    EdExtPt {
        x: xm,
        y: ym,
        z: f.one(),
        t: f.mul(&xm, &ym),
    }
}

#[inline]
pub fn ed_neg<const C: bool>(p: &EdExtPt, f: &MontField<C>) -> EdExtPt {
    EdExtPt {
        x: f.neg(&p.x),
        y: p.y,
        z: p.z,
        t: f.neg(&p.t),
    }
}

pub fn ed_to_affine<const C: bool>(p: &EdExtPt, f: &MontField<C>) -> EdAffPt {
    let zi = f.inv(&p.z);
    let xm = f.mul(&p.x, &zi);
    let ym = f.mul(&p.y, &zi);
    EdAffPt {
        x: f.to_normal(&xm),
        y: f.to_normal(&ym),
    }
}

#[inline]
pub fn ed_add_complete<const C: bool>(
    p1: &EdExtPt,
    p2: &EdExtPt,
    k2d_m: &U256,
    f: &MontField<C>,
) -> EdExtPt {
    let a = f.mul(&f.sub(&p1.y, &p1.x), &f.sub(&p2.y, &p2.x));
    let b = f.mul(&f.add(&p1.y, &p1.x), &f.add(&p2.y, &p2.x));
    let c = f.const_mul_mont(&f.mul(&p1.t, &p2.t), k2d_m);
    let d = f.const_mul(&f.mul(&p1.z, &p2.z), 2);
    let e = f.sub(&b, &a);
    let ff = f.sub(&d, &c);
    let g = f.add(&d, &c);
    let h = f.add(&b, &a);
    EdExtPt {
        x: f.mul(&e, &ff),
        y: f.mul(&g, &h),
        z: f.mul(&ff, &g),
        t: f.mul(&e, &h),
    }
}

#[inline]
pub fn ed_dbl<const C: bool>(p: &EdExtPt, f: &MontField<C>) -> EdExtPt {
    let a = f.sqr(&p.x);
    let b = f.sqr(&p.y);
    let c = f.const_mul(&f.sqr(&p.z), 2);
    let d = f.neg(&a);
    let e = f.sub(&f.sub(&f.sqr(&f.add(&p.x, &p.y)), &a), &b);
    let g = f.add(&d, &b);
    let ff = f.sub(&g, &c);
    let h = f.sub(&d, &b);
    EdExtPt {
        x: f.mul(&e, &ff),
        y: f.mul(&g, &h),
        z: f.mul(&ff, &g),
        t: f.mul(&e, &h),
    }
}

pub fn ed25519_scalar_mul_complete<const C: bool>(
    k_in: &U256,
    pt_norm: &EdAffPt,
    f: &MontField<C>,
) -> EdAffPt {
    let pr = params();
    let k2d_m = f.to_mont(&add_mod_u256(&pr.d, &pr.d, &f.p));
    let p_ext = ed_from_affine(pt_norm, f);
    let mut res = ed_inf(f);
    let nbits = k_in.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        res = ed_add_complete(&res, &res, &k2d_m, f);
        if k_in.get_bit(i) != 0 {
            res = ed_add_complete(&res, &p_ext, &k2d_m, f);
        }
        i -= 1;
    }
    ed_to_affine(&res, f)
}

pub fn ed25519_scalar_mul_wnaf<const C: bool>(
    k_in: &U256,
    pt_norm: &EdAffPt,
    f: &MontField<C>,
    w: i32,
) -> EdAffPt {
    if k_in.is_zero() {
        return EdAffPt {
            x: U256::ZERO,
            y: U256::ONE,
        };
    }
    let pr = params();
    let k2d_m = f.to_mont(&add_mod_u256(&pr.d, &pr.d, &f.p));
    let p_ext = ed_from_affine(pt_norm, f);
    let count = 1usize << (w - 2);
    let mut tbl = Vec::with_capacity(count);
    tbl.push(p_ext);
    if count > 1 {
        let p2 = ed_dbl(&p_ext, f);
        for _ in 1..count {
            let next = ed_add_complete(tbl.last().unwrap(), &p2, &k2d_m, f);
            tbl.push(next);
        }
    }
    let digits = ed_wnaf(*k_in, w);
    let mut res = ed_inf(f);
    for &d in digits.iter().rev() {
        res = ed_dbl(&res, f);
        if d > 0 {
            res = ed_add_complete(&res, &tbl[(d >> 1) as usize], &k2d_m, f);
        } else if d < 0 {
            res = ed_add_complete(&res, &ed_neg(&tbl[((-d) >> 1) as usize], f), &k2d_m, f);
        }
    }
    ed_to_affine(&res, f)
}

#[inline(never)]
pub fn ed25519_scalar_mul_ladder_ct<const C: bool>(
    k_in: &U256,
    pt_norm: &EdAffPt,
    f: &MontField<C>,
) -> EdAffPt {
    let pr = params();
    let k2d_m = f.to_mont(&add_mod_u256(&pr.d, &pr.d, &f.p));
    let mut r0 = ed_inf(f);
    let mut r1 = ed_from_affine(pt_norm, f);
    for i in (0..256).rev() {
        let bit = k_in.get_bit(i);
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
        f.cswap(&mut r0.t, &mut r1.t, bit);
        let sum = ed_add_complete(&r0, &r1, &k2d_m, f);
        let dbl = ed_add_complete(&r0, &r0, &k2d_m, f);
        r1 = sum;
        r0 = dbl;
        f.cswap(&mut r0.x, &mut r1.x, bit);
        f.cswap(&mut r0.y, &mut r1.y, bit);
        f.cswap(&mut r0.z, &mut r1.z, bit);
        f.cswap(&mut r0.t, &mut r1.t, bit);
    }
    ed_to_affine(&r0, f)
}

pub fn ed25519_encode_point(pt: &EdAffPt) -> [u8; 32] {
    let mut out = [0u8; 32];
    pt.y.to_le_bytes(&mut out);
    out[31] |= ((pt.x.d[0] & 1) as u8) << 7;
    out
}

pub fn ed25519_decode_point<const C: bool>(enc: &[u8; 32], f: &MontField<C>) -> Option<EdAffPt> {
    let pr = params();
    let mut tmp = *enc;
    let x_lsb = (tmp[31] >> 7) & 1;
    tmp[31] &= 0x7F;
    let y = U256::from_le_bytes(&tmp);
    if y >= f.p {
        return None;
    }

    let ym = f.to_mont(&y);
    let dm = f.to_mont(&pr.d);
    let y2 = f.mont_mul_raw(&ym, &ym);
    let u = f.sub(&y2, &f.one());
    let v = f.add(&f.mont_mul_raw(&dm, &y2), &f.one());
    let v2 = f.mont_mul_raw(&v, &v);
    let v3 = f.mont_mul_raw(&v2, &v);
    let v6 = f.mont_mul_raw(&v3, &v3);
    let v7 = f.mont_mul_raw(&v6, &v);
    let uv3 = f.mont_mul_raw(&u, &v3);
    let uv7 = f.mont_mul_raw(&u, &v7);

    let mut pw = f.one();
    let nbits = pr.p_minus_5_div_8.bit_length();
    let mut i = nbits - 1;
    while i >= 0 {
        pw = f.mont_mul_raw(&pw, &pw);
        if pr.p_minus_5_div_8.get_bit(i) != 0 {
            pw = f.mont_mul_raw(&pw, &uv7);
        }
        i -= 1;
    }
    let mut xm = f.mont_mul_raw(&uv3, &pw);

    let mut vx2 = f.mont_mul_raw(&v, &f.mont_mul_raw(&xm, &xm));
    if vx2 != u {
        if vx2 != f.neg(&u) {
            return None;
        }
        xm = f.mont_mul_raw(&xm, &f.to_mont(&pr.sqrt_m1));
        vx2 = f.mont_mul_raw(&v, &f.mont_mul_raw(&xm, &xm));
        if vx2 != u {
            return None;
        }
    }
    let mut x = f.to_normal(&xm);
    if x.is_zero() && x_lsb == 1 {
        return None;
    }
    if ((x.d[0] & 1) as u8) != x_lsb {
        x = neg_mod_u256(&x, &f.p);
    }
    Some(EdAffPt { x, y })
}

pub fn reduce_512_le_mod_l(bytes64: &[u8; 64]) -> U256 {
    let pr = params();
    let mut x = U512::default();
    for limb in 0..8 {
        let off = limb * 8;
        let mut v = 0u64;
        for j in (0..8).rev() {
            v = (v << 8) | (bytes64[off + j] as u64);
        }
        x.d[limb] = v;
    }
    mod_reduce_512(&x, &pr.l)
}

pub fn ed25519_public_key<const C: bool>(sk: &[u8; 32], f: &MontField<C>) -> [u8; 32] {
    let pr = params();
    let h = sha512(sk);
    let mut scalar_b = [0u8; 32];
    scalar_b.copy_from_slice(&h[..32]);
    let a = decode_scalar_25519(&scalar_b);
    let a_pt = ed25519_scalar_mul_wnaf(&a, &pr.b_norm, f, 4);
    ed25519_encode_point(&a_pt)
}

pub fn ed25519_sign<const C: bool>(sk: &[u8; 32], msg: &[u8], f: &MontField<C>) -> [u8; 64] {
    let pr = params();
    let h = sha512(sk);
    let mut scalar_b = [0u8; 32];
    scalar_b.copy_from_slice(&h[..32]);
    let a = decode_scalar_25519(&scalar_b);
    let a_pt = ed25519_scalar_mul_wnaf(&a, &pr.b_norm, f, 4);
    let a_enc = ed25519_encode_point(&a_pt);

    let mut buf = Vec::with_capacity(64 + msg.len());
    buf.extend_from_slice(&h[32..]);
    buf.extend_from_slice(msg);
    let r_hash = sha512(&buf);
    let r = reduce_512_le_mod_l(&r_hash);

    let r_pt = ed25519_scalar_mul_wnaf(&r, &pr.b_norm, f, 4);
    let r_enc = ed25519_encode_point(&r_pt);

    buf.clear();
    buf.extend_from_slice(&r_enc);
    buf.extend_from_slice(&a_enc);
    buf.extend_from_slice(msg);
    let k_hash = sha512(&buf);
    let k = reduce_512_le_mod_l(&k_hash);

    let s = add_mod_u256(&r, &mul_mod_u256(&k, &a, &pr.l), &pr.l);
    let mut sig = [0u8; 64];
    sig[..32].copy_from_slice(&r_enc);
    let mut s_bytes = [0u8; 32];
    s.to_le_bytes(&mut s_bytes);
    sig[32..].copy_from_slice(&s_bytes);
    sig
}

pub fn ed25519_verify<const C: bool>(
    pk: &[u8; 32],
    msg: &[u8],
    sig: &[u8; 64],
    f: &MontField<C>,
) -> bool {
    let pr = params();
    let a_pt = match ed25519_decode_point(pk, f) {
        Some(p) => p,
        None => return false,
    };
    let sig_r: [u8; 32] = sig[..32].try_into().unwrap();
    let r_pt = match ed25519_decode_point(&sig_r, f) {
        Some(p) => p,
        None => return false,
    };
    let s = U256::from_le_bytes(&sig[32..]);
    if s >= pr.l {
        return false;
    }

    let mut buf = Vec::with_capacity(64 + msg.len());
    buf.extend_from_slice(&sig[..32]);
    buf.extend_from_slice(pk);
    buf.extend_from_slice(msg);
    let k_hash = sha512(&buf);
    let k = reduce_512_le_mod_l(&k_hash);

    let k2d_m = f.to_mont(&add_mod_u256(&pr.d, &pr.d, &f.p));
    let lhs = ed25519_scalar_mul_wnaf(&s, &pr.b_norm, f, 4);
    let k_a = ed25519_scalar_mul_wnaf(&k, &a_pt, f, 4);
    let rhs_ext = ed_add_complete(
        &ed_from_affine(&r_pt, f),
        &ed_from_affine(&k_a, f),
        &k2d_m,
        f,
    );
    let rhs = ed_to_affine(&rhs_ext, f);
    lhs == rhs
}
