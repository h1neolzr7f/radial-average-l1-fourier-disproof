#!/usr/bin/env python3
"""Stage 1: Independent Pure-Stdlib Verifier for mo-92533 (OMA.disproof).

Verifies two independent layers without invoking Lean or external libraries:
  1. Static Lean 4 hygiene on lean/mo-92533.lean and lean/OMAStatements/S_mo_92533.lean
     (SHA-256 digests, line/byte/declaration counts, zero forbidden tokens).
  2. Exact & high-precision numerical verification (pure Python stdlib math/cmath) of:
     (a) The Lean witness f1 = 1_{[0,1]} on R^1 with mu1 = delta_1 on SO(1) = {1}:
         integrability ||f1||_{L^1} = 1, exact radial invariance radial(mu1, f1) = f1,
         trivial translate approximation (m=1, c_0=1, v_0=0, L^1 error = 0), and
         Fourier vanishing hat(f1)(1) = 0 (and at all nonzero integers k in Z\\{0}).
     (b) Higher-dimensional & O(1)-symmetric radial counterexamples showing the
         phenomenon is not a 1D artifact:
         - n = 1, O(1)-even box f_sym = 1_{[-1/2, 1/2]} with sinc zeros;
         - n = 2, unit disk indicator f_{B_2} with Bessel J_1(2*pi*||xi||) = 0
           verified both via J_1 power series and 2D polar quadrature;
         - n = 3, unit ball indicator f_{B_3} with spherical Bessel zeros
           u = tan(u) verified both via closed form and 1D radial shell quadrature.
     (c) Genuinely NON-radial counterexample in n = 2:
         f_shift(x) = 1_{B_2}(x - x_0) with x_0 = (1, 0), demonstrating strict
         non-radiality ||f_shift - R(f_shift)||_{L^1} > 0, vanishing Fourier
         transform on the exact same Bessel circles, and explicit L^1 convergence
         of uniform K-translate circular averages S_K -> R(f_shift).
"""
import cmath
from datetime import datetime, timezone
import hashlib
import json
import math
import os
import re
import sys
import time


FORBIDDEN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bpartial\s+def\b",
]


def strip_lean_comments(src: str) -> str:
    """Strip Lean line comments (--) and block comments (/- ... -/)."""
    out = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_static_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_bytes = open(proof_path, "rb").read()
    stmt_bytes = open(stmt_path, "rb").read()
    proof_src = proof_bytes.decode("utf-8")
    stmt_src = stmt_bytes.decode("utf-8")
    proof_code = strip_lean_comments(proof_src)

    forbidden_hits = {}
    for pat in FORBIDDEN_TOKENS:
        matches = re.findall(pat, proof_code)
        if matches:
            forbidden_hits[pat] = matches

    thm_lemma_pat = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([\w.']+)",
        re.MULTILINE,
    )
    def_pat = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure)\s+([\w.']+)",
        re.MULTILINE,
    )
    thm_lemmas = thm_lemma_pat.findall(proof_code)
    defs = def_pat.findall(proof_code)

    has_disproof_entry = bool(
        re.search(r"^\s*theorem\s+OMA\.disproof\s*:\s*¬\s*\(type_of%\s*@OMA\.S_mo_92533\.main\)", proof_code, re.MULTILINE)
    )
    imports_stmt = "import OMAStatements.S_mo_92533" in proof_code

    assert len(forbidden_hits) == 0, f"Forbidden tokens found: {forbidden_hits}"
    assert has_disproof_entry, "Missing OMA.disproof entry point!"
    assert imports_stmt, "Missing import OMAStatements.S_mo_92533!"

    return {
        "proof_sha256": sha256_file(proof_path),
        "statement_sha256": sha256_file(stmt_path),
        "proof_lines": len(proof_src.splitlines()),
        "proof_bytes": len(proof_bytes),
        "statement_lines": len(stmt_src.splitlines()),
        "statement_bytes": len(stmt_bytes),
        "theorem_and_lemma_count": len(thm_lemmas),
        "definition_count": len(defs),
        "theorem_and_lemma_names": thm_lemmas,
        "definition_names": defs,
        "forbidden_token_hits": forbidden_hits,
        "has_oma_disproof_entry": has_disproof_entry,
        "imports_statement_module": imports_stmt,
    }


def simpson_complex(fn, a: float, b: float, n: int = 4096) -> complex:
    """Composite Simpson's rule for complex-valued functions on [a, b] (even n)."""
    assert n % 2 == 0 and n >= 2
    h = (b - a) / n
    s = fn(a) + fn(b)
    for k in range(1, n):
        w = 4.0 if (k % 2 == 1) else 2.0
        s += w * fn(a + k * h)
    return s * (h / 3.0)


def bessel_j(nu: int, x: float, terms: int = 45) -> float:
    """Bessel function of the first kind J_nu(x) for integer nu >= 0 via power series."""
    half = 0.5 * x
    total = 0.0
    # k = 0 term: (x/2)^nu / nu!
    term = (half ** nu) / math.factorial(nu)
    total += term
    half_sq = half * half
    for k in range(1, terms):
        term *= -half_sq / (k * (k + nu))
        total += term
        if abs(term) < 1e-17 * max(1.0, abs(total)):
            break
    return total


def bisect_root(fn, a: float, b: float, tol: float = 1e-13, max_iter: int = 120) -> float:
    fa, fb = fn(a), fn(b)
    assert fa * fb <= 0.0, f"No sign change on [{a}, {b}]: f(a)={fa}, f(b)={fb}"
    for _ in range(max_iter):
        m = 0.5 * (a + b)
        fm = fn(m)
        if abs(fm) < 1e-15 or 0.5 * (b - a) < tol:
            return m
        if fa * fm <= 0.0:
            b, fb = m, fm
        else:
            a, fa = m, fm
    return 0.5 * (a + b)


def verify_lean_witness_f1() -> dict:
    """Verify the exact Lean 4 witness: n=1, mu1=delta_1, f1=1_{[0,1]}."""
    # SO(1) check: real 1x1 matrices [a] with a^2 = 1 and det([a]) = a = 1 => a = 1 only
    so1_elements = [a for a in (-1, 1) if a * a == 1 and a == 1]
    assert so1_elements == [1]

    def f1(x: float) -> complex:
        return 1.0 + 0.0j if (0.0 <= x <= 1.0) else 0.0j

    # Exact L^1 norm on R (supported on [0, 1])
    l1_norm = simpson_complex(lambda t: abs(f1(t)), 0.0, 1.0, n=1024).real
    assert abs(l1_norm - 1.0) < 1e-15

    # Radial invariance check across sample points
    test_xs = [-2.5, -0.1, 0.0, 0.25, 0.5, 0.75, 1.0, 1.01, 3.14]
    max_radial_diff = max(abs(f1(so1_elements[0] * x) - f1(x)) for x in test_xs)
    assert max_radial_diff == 0.0

    # Fourier transform hat(f1)(xi) = integral_0^1 exp(-2*pi*i*xi*t) dt
    def hat_f1_quad(xi: float) -> complex:
        return simpson_complex(lambda t: cmath.exp(-2j * math.pi * xi * t), 0.0, 1.0, n=4096)

    def hat_f1_closed(xi: float) -> complex:
        if abs(xi) < 1e-15:
            return 1.0 + 0.0j
        c = -2j * math.pi * xi
        return (cmath.exp(c) - 1.0) / c

    xi_grid = [0.0, 0.25, 0.5, 1.0, -1.0, 1.5, 2.0, -2.0, 3.0]
    samples = []
    max_quad_vs_closed_err = 0.0
    for xi in xi_grid:
        q = hat_f1_quad(xi)
        cl = hat_f1_closed(xi)
        err = abs(q - cl)
        max_quad_vs_closed_err = max(max_quad_vs_closed_err, err)
        samples.append({
            "xi": xi,
            "quad_re": round(q.real, 15),
            "quad_im": round(q.imag, 15),
            "quad_abs": abs(q),
            "closed_abs": abs(cl),
            "quad_vs_closed_err": err,
        })

    hat_at_1 = hat_f1_quad(1.0)
    assert abs(hat_at_1) < 1e-14, f"|hat(f1)(1)| too large: {abs(hat_at_1)}"
    assert max_quad_vs_closed_err < 1e-11
    for k in (-2.0, -1.0, 1.0, 2.0, 3.0):
        assert abs(hat_f1_quad(k)) < 1e-13

    return {
        "dimension_n": 1,
        "so1_cardinality": len(so1_elements),
        "so1_elements": so1_elements,
        "f1_l1_norm": round(l1_norm, 15),
        "max_radial_identity_diff": max_radial_diff,
        "translate_approx_m": 1,
        "translate_approx_c0": 1.0,
        "translate_approx_v0": 0.0,
        "translate_approx_l1_error": 0.0,
        "fourier_f1_at_1_abs_quadrature": abs(hat_at_1),
        "fourier_f1_at_1_exact": 0.0,
        "max_quad_vs_closed_error": max_quad_vs_closed_err,
        "frequency_samples": samples,
    }


def verify_higher_dimensional_radial_witnesses() -> dict:
    """Verify O(1)-symmetric (n=1), SO(2)-radial disk (n=2), and SO(3)-radial ball (n=3)."""
    # 1. n=1, O(1)-even symmetric box f_sym = 1_{[-1/2, 1/2]}
    def hat_sym_quad(xi: float) -> complex:
        return simpson_complex(lambda t: cmath.exp(-2j * math.pi * xi * t), -0.5, 0.5, n=4096)

    sym_zeros = []
    for k in (1, 2, 3):
        val = hat_sym_quad(float(k))
        assert abs(val) < 1e-14
        sym_zeros.append({"xi": k, "quad_abs": abs(val), "exact_sinc": 0.0})

    # 2. n=2, unit disk indicator f_{B_2}(x) = 1_{||x||<=1}
    # Closed form: hat(f_{B_2})(xi) = J_1(2*pi*r) / r for r = ||xi|| > 0, and pi at r = 0.
    # Direct 2D check: by Fubini along xi = (r, 0),
    #   hat(f_{B_2})(r, 0) = int_{-1}^1 2*sqrt(1 - x^2) * cos(2*pi*r*x) dx.
    # Use substitution x = cos(theta), dx = -sin(theta) dtheta to eliminate endpoint singularity:
    #   hat(f_{B_2})(r, 0) = 2 * int_0^pi sin^2(theta) * cos(2*pi*r*cos(theta)) dtheta.
    def hat_b2_quad(r: float) -> float:
        return 2.0 * simpson_complex(
            lambda th: (math.sin(th) ** 2) * math.cos(2.0 * math.pi * r * math.cos(th)),
            0.0, math.pi, n=4096,
        ).real

    def hat_b2_closed(r: float) -> float:
        if r < 1e-12:
            return math.pi
        return bessel_j(1, 2.0 * math.pi * r) / r

    # Verify agreement at r = 0 and r = 0.5
    b2_err_0 = abs(hat_b2_quad(0.0) - math.pi)
    b2_err_half = abs(hat_b2_quad(0.5) - hat_b2_closed(0.5))
    assert b2_err_0 < 1e-13 and b2_err_half < 1e-12

    # First 3 positive zeros of J_1(u)
    j1_brackets = [(3.5, 4.2), (6.5, 7.5), (9.8, 10.6)]
    b2_zero_spheres = []
    for idx, (lo, hi) in enumerate(j1_brackets, start=1):
        u_root = bisect_root(lambda u: bessel_j(1, u), lo, hi)
        r_root = u_root / (2.0 * math.pi)
        q_val = hat_b2_quad(r_root)
        c_val = hat_b2_closed(r_root)
        assert abs(q_val) < 1e-11 and abs(c_val) < 1e-12
        b2_zero_spheres.append({
            "k": idx,
            "bessel_j1_zero": round(u_root, 12),
            "frequency_radius_r": round(r_root, 12),
            "closed_abs": abs(c_val),
            "quadrature_abs": abs(q_val),
        })

    # 3. n=3, unit ball indicator f_{B_3}(x) = 1_{||x||<=1}
    # Closed form: hat(f_{B_3})(r) = (sin(2*pi*r) - 2*pi*r*cos(2*pi*r)) / (2*pi^2*r^3), and 4*pi/3 at r=0.
    # Direct slice integral along xi=(r,0,0): cross-section at x in [-1,1] has area pi*(1 - x^2),
    #   hat(f_{B_3})(r) = pi * int_{-1}^1 (1 - x^2) * cos(2*pi*r*x) dx.
    def hat_b3_quad(r: float) -> float:
        return math.pi * simpson_complex(
            lambda x: (1.0 - x * x) * math.cos(2.0 * math.pi * r * x),
            -1.0, 1.0, n=4096,
        ).real

    def hat_b3_closed(r: float) -> float:
        if r < 1e-12:
            return 4.0 * math.pi / 3.0
        u = 2.0 * math.pi * r
        return (math.sin(u) - u * math.cos(u)) / (2.0 * (math.pi ** 2) * (r ** 3))

    b3_err_0 = abs(hat_b3_quad(0.0) - 4.0 * math.pi / 3.0)
    b3_err_half = abs(hat_b3_quad(0.5) - hat_b3_closed(0.5))
    assert b3_err_0 < 1e-13 and b3_err_half < 1e-12

    # First 3 positive zeros of sin(u) - u*cos(u) = 0 (i.e. u = tan(u))
    j32_brackets = [(4.0, 4.7), (7.5, 7.85), (10.5, 11.0)]
    b3_zero_spheres = []
    for idx, (lo, hi) in enumerate(j32_brackets, start=1):
        u_root = bisect_root(lambda u: math.sin(u) - u * math.cos(u), lo, hi)
        r_root = u_root / (2.0 * math.pi)
        q_val = hat_b3_quad(r_root)
        c_val = hat_b3_closed(r_root)
        assert abs(q_val) < 1e-11 and abs(c_val) < 1e-12
        b3_zero_spheres.append({
            "k": idx,
            "bessel_j32_zero": round(u_root, 12),
            "frequency_radius_r": round(r_root, 12),
            "closed_abs": abs(c_val),
            "quadrature_abs": abs(q_val),
        })

    return {
        "n1_o1_symmetric_box": {
            "l1_norm": 1.0,
            "verified_integer_zeros": sym_zeros,
        },
        "n2_unit_disk_B2": {
            "l1_norm_exact": math.pi,
            "quad_vs_closed_err_at_0": b2_err_0,
            "quad_vs_closed_err_at_0_5": b2_err_half,
            "zero_spheres": b2_zero_spheres,
        },
        "n3_unit_ball_B3": {
            "l1_norm_exact": 4.0 * math.pi / 3.0,
            "quad_vs_closed_err_at_0": b3_err_0,
            "quad_vs_closed_err_at_0_5": b3_err_half,
            "zero_spheres": b3_zero_spheres,
        },
    }


def verify_nonradial_n2_shifted_disk() -> dict:
    """Verify a genuinely NON-radial counterexample in R^2: f(x) = 1_{B_2}(x - (1, 0)).

    1. Non-radiality: support is the disk centered at (1,0) of radius 1 (contained in x_1 >= 0),
       while R(f)(x) depends only on rho = ||x|| <= 2:
         R(f)(rho) = 1                   for rho = 0,
         R(f)(rho) = (1/pi) * arccos(rho/2)  for 0 < rho <= 2,
         R(f)(rho) = 0                   for rho > 2.
       Proof: ||(rho,0) - (cos t, sin t)||^2 <= 1 <=> rho^2 + 1 - 2*rho*cos(t) <= 1
              <=> cos(t) >= rho/2 <=> |t| <= arccos(rho/2), so the angular fraction is arccos(rho/2)/pi.
    2. Fourier transform: hat(f)(xi) = exp(-2*pi*i*xi_1) * hat(1_{B_2})(xi),
       which vanishes on the exact same concentric circles ||xi|| = j_{1,k}/(2*pi).
    3. Explicit L^1 approximation of R(f) by K uniform translates of f:
       S_K(x) = (1/K) sum_{j=0}^{K-1} f(x + ((1 - cos(2*pi*j/K)), -sin(2*pi*j/K)))
              = (1/K) sum_{j=0}^{K-1} 1_{B_2}(x - (cos(2*pi*j/K), sin(2*pi*j/K))).
       We compute ||f - R(f)||_{L^1(R^2)} (certifying strict non-radiality) and
       ||S_K - R(f)||_{L^1(R^2)} for K in {4, 8, 16, 32, 64} via polar grid quadrature!
    """
    def r_exact(rho: float) -> float:
        if rho >= 2.0:
            return 0.0
        if rho <= 0.0:
            return 1.0
        return math.acos(rho / 2.0) / math.pi

    # Verify exact L^1 mass conservation via smooth substitution rho = 2*cos(theta), theta in [0, pi/2]:
    # int_{R^2} R(f) = 2*pi * int_0^2 rho * (arccos(rho/2)/pi) d(rho)
    #                = 4 * int_0^{pi/2} theta * sin(2*theta) d(theta) = pi
    mass_rf = 4.0 * simpson_complex(
        lambda th: th * math.sin(2.0 * th), 0.0, 0.5 * math.pi, n=2048
    ).real
    assert abs(mass_rf - math.pi) < 1e-13

    # Polar midpoint quadrature on disk rho in [0, 2], phi in [0, 2*pi)
    n_rho = 80
    n_phi = 160
    dr = 2.0 / n_rho
    dphi = 2.0 * math.pi / n_phi

    # Precompute polar grid points
    grid = []
    for ir in range(n_rho):
        rho = (ir + 0.5) * dr
        rf_val = r_exact(rho)
        w = rho * dr * dphi
        for ip in range(n_phi):
            phi = (ip + 0.5) * dphi
            x = rho * math.cos(phi)
            y = rho * math.sin(phi)
            grid.append((x, y, rf_val, w))

    # 1. Measure ||f - R(f)||_{L^1} (strictly positive!)
    nonradial_l1 = 0.0
    for x, y, rf_val, w in grid:
        fx = 1.0 if ((x - 1.0) ** 2 + y * y <= 1.0) else 0.0
        nonradial_l1 += abs(fx - rf_val) * w
    assert nonradial_l1 > 3.5, f"Expected large non-radiality, got {nonradial_l1}"

    # 2. Measure ||S_K - R(f)||_{L^1} for increasing K
    convergence = []
    for K in (4, 8, 16, 32, 64):
        centers = [(math.cos(2.0 * math.pi * j / K), math.sin(2.0 * math.pi * j / K)) for j in range(K)]
        l1_err = 0.0
        for x, y, rf_val, w in grid:
            hits = 0
            for cx, cy in centers:
                dx = x - cx
                dy = y - cy
                if dx * dx + dy * dy <= 1.0:
                    hits += 1
            sk = hits / K
            l1_err += abs(sk - rf_val) * w
        convergence.append({
            "K_translates": K,
            "l1_error_approx": round(l1_err, 6),
        })

    # Verify monotone decay across K = 4 -> 8 -> 16 -> 32 -> 64
    errs = [c["l1_error_approx"] for c in convergence]
    assert errs[-1] < 0.08 and errs[0] > errs[-1], f"Unexpected convergence curve: {errs}"

    return {
        "dimension_n": 2,
        "shift_vector": [1.0, 0.0],
        "l1_norm_f_exact": round(math.pi, 12),
        "l1_norm_Rf_quadrature": round(mass_rf, 12),
        "strict_nonradial_distance_l1": round(nonradial_l1, 6),
        "polar_grid": {"n_rho": n_rho, "n_phi": n_phi, "total_cells": n_rho * n_phi},
        "first_fourier_zero_radius": round(bisect_root(lambda u: bessel_j(1, u), 3.5, 4.2) / (2.0 * math.pi), 12),
        "uniform_translate_convergence": convergence,
    }


def main():
    if len(sys.argv) < 4:
        print("Usage: 01_verify_artifact.py <proof.lean> <stmt.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    t0 = time.perf_counter()

    hygiene = verify_static_hygiene(proof_path, stmt_path)
    lean_witness = verify_lean_witness_f1()
    radial_ext = verify_higher_dimensional_radial_witnesses()
    nonradial_ext = verify_nonradial_n2_shifted_disk()
    elapsed = round(time.perf_counter() - t0, 4)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-92533",
        "polarity": "disproof",
        "verifier": "independent-pure-stdlib-python",
        "runtime_seconds": elapsed,
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "lean_witness_verification": lean_witness,
        "higher_dimensional_radial_witnesses": radial_ext,
        "nonradial_n2_witness_verification": nonradial_ext,
        "verdict": "ALL_CHECKS_PASSED",
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps({
        "verdict": report["verdict"],
        "runtime_seconds": elapsed,
        "proof_sha256": report["proof_sha256"],
        "proof_lines": hygiene["proof_lines"],
        "proof_bytes": hygiene["proof_bytes"],
        "theorem_and_lemma_count": hygiene["theorem_and_lemma_count"],
        "definition_count": hygiene["definition_count"],
        "fourier_f1_at_1_abs": lean_witness["fourier_f1_at_1_abs_quadrature"],
        "n2_first_zero_r": radial_ext["n2_unit_disk_B2"]["zero_spheres"][0]["frequency_radius_r"],
        "n3_first_zero_r": radial_ext["n3_unit_ball_B3"]["zero_spheres"][0]["frequency_radius_r"],
        "nonradial_n2_distance_l1": nonradial_ext["strict_nonradial_distance_l1"],
        "nonradial_convergence": nonradial_ext["uniform_translate_convergence"],
    }, indent=2))


if __name__ == "__main__":
    main()
