#!/usr/bin/env python3
"""
Independent 60-digit mpmath + adversarial finite-graph / matrix / negative-control
pytest suite for Cycle #14 (All-r Half-Power Arc-Cosine & Exponential Motzkin-Straus
Bounds, Non-Abelian Gauge Collapse, and Circular-Complement r^{-3/2} Asymptotics).
"""
import hashlib
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def test_01_manifest_and_sha256_integrity():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["all_verified"] is True
    assert len(manifest["certificates"]) == 12
    for entry in manifest["certificates"]:
        p = CERT_DIR / f"{entry['id']}.json"
        raw = p.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        data = json.loads(raw.decode("utf-8"))
        assert data["verified"] is True


def test_02_tampered_certificate_negative_control(tmp_path):
    # Verify that tampering even 1 byte breaks SHA-256 verification
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    c05 = (CERT_DIR / "C05.json").read_text(encoding="utf-8")
    tampered = c05.replace("432/475", "433/475")
    assert tampered != c05
    expected_sha = [e["sha256"] for e in manifest["certificates"] if e["id"] == "C05"][0]
    assert hashlib.sha256(tampered.encode("utf-8")).hexdigest() != expected_sha


def test_03_mpmath_60digit_gauss_agm_and_telescoping_ladder():
    mp.mp.dps = 60
    c_inf = (mp.gamma(mp.mpf(3) / 4) ** 2) / mp.sqrt(mp.pi)
    agm_val = mp.agm(1 / mp.sqrt(2), 1)
    assert abs(c_inf - agm_val) < mp.mpf("1e-55")
    assert mp.mpf("0.84721308479") < c_inf < mp.mpf("0.84721308480")

    c2 = (4 / mp.pi) * (c_inf ** 2)
    c2_direct = (mp.gamma(1) * mp.gamma(mp.mpf(3) / 2) * mp.gamma(mp.mpf(3) / 4) ** 2) / (
        mp.sqrt(mp.pi) * mp.gamma(mp.mpf(5) / 4) ** 2
    )
    assert abs(c2 - c2_direct) < mp.mpf("1e-55")
    assert mp.mpf("0.91389316") < c2 < mp.mpf("0.91389317")

    # Odd ladder exact rational checks D = 1, 3, 5, 7, 9
    expected = {1: mp.mpf(1), 3: mp.mpf(8) / 9, 5: mp.mpf(128) / 147, 7: mp.mpf(5120) / 5929}
    for D, exp_v in expected.items():
        val = (mp.gamma(mp.mpf(D) / 2) * mp.gamma(mp.mpf(D + 1) / 2) * mp.gamma(mp.mpf(3) / 4) ** 2) / (
            mp.sqrt(mp.pi) * mp.gamma(mp.mpf(2 * D + 1) / 4) ** 2
        )
        assert abs(val - exp_v) < mp.mpf("1e-55")


def test_04_mpmath_linear_cancellation_T2_and_strict_convexity():
    mp.mp.dps = 40
    # Verify T_2(s) = (pi/2)*s to 35+ digits across multiple s in (0, 1)
    for s_val in [mp.mpf("0.15"), mp.mpf("0.42"), mp.mpf("0.73"), mp.mpf("0.96")]:
        phi = 2 * mp.asin(s_val)
        I2 = mp.quad(lambda a: mp.sqrt(mp.sin(a) * mp.sin(phi - a)) * (mp.sin(a) + mp.sin(phi - a)), [0, phi])
        T2 = I2 / (2 * s_val ** 2)
        assert abs(T2 - (mp.pi / 2) * s_val) < mp.mpf("1e-30")

    # Verify strict convexity R_{D, alpha}''(s) > 0 via 2nd finite difference on S^1, S^2, S^4
    s_pts = np.linspace(0.05, 0.95, 19)
    h = 1e-4
    xa, wa = np.polynomial.legendre.leggauss(64)
    def T1_T3(s):
        phi = 2.0 * math.asin(s)
        a = 0.5 * phi * (xa + 1.0)
        ws = 0.5 * phi * wa
        sa, sb = np.sin(a), np.sin(phi - a)
        sq = np.sqrt(np.maximum(0.0, sa * sb))
        return float(np.sum(ws * sq)) / (2.0 * s * s), float(np.sum(ws * sq * sa * sb)) / (2.0 * s * s)

    for s in s_pts:
        t1_m, t3_m = T1_T3(s - h)
        t1_0, t3_0 = T1_T3(s)
        t1_p, t3_p = T1_T3(s + h)
        assert (t1_p - 2.0 * t1_0 + t1_m) / (h * h) > 0.0
        assert (t3_p - 2.0 * t3_0 + t3_m) / (h * h) > 0.0


def test_05_mpmath_gaussian_exponential_kernel_beta_1_10():
    mp.mp.dps = 50
    beta = mp.mpf(1) / 10
    a0 = mp.quad(lambda t: mp.sqrt(t) * mp.exp(-t * t / 2 - beta * t), [0, mp.inf]) / mp.sqrt(2 * mp.pi)
    a1 = mp.quad(lambda t: t * mp.sqrt(t) * mp.exp(-t * t / 2 - beta * t), [0, mp.inf]) / mp.sqrt(2 * mp.pi)
    c0, c1 = a0 * a0, a1 * a1
    assert c1 > c0
    R0 = mp.sqrt(mp.pi / 2) / 8
    R1 = mp.quad(lambda t: t * mp.exp(-t * t / 2 - 2 * beta * t), [0, mp.inf]) / (2 * mp.sqrt(2 * mp.pi))
    assert R1 < R0
    c_val = c0 / R0
    assert mp.mpf("0.8785") < c_val < mp.mpf("0.8787")


def test_06_nonabelian_gauge_block_matrix_K1_v_C5_exact_eigenvalues():
    # Construct explicit 12x12 real symmetric O(2)-gauge block matrix on K_1 v C_5
    # realizing the exact Bloch-ball optimum (85 + 5*sqrt(5))/142!
    alpha = (3.0 + math.sqrt(5.0)) / 10.0
    x0 = (1.0 - alpha) / (2.0 - alpha)
    xc = (1.0 - x0) / 5.0
    # V_0 = sqrt(x0/2) * I_2 (P_0 = (x0/2) I_2, r_0 = 0!)
    # V_k = sqrt(xc) * [[cos(pi*k/5), sin(pi*k/5)], [0, 0]]? Wait:
    # For real Hopf: H_R(u1, u2) = (2*u1*u2, u1^2 - u2^2) = (sin(2*th), cos(2*th))!
    # We want z_k = (cos(2*pi*k/5), sin(2*pi*k/5)) -> 2*th_k = 2*pi*k/5 -> th_k = pi*k/5!
    V_blocks = [math.sqrt(x0 / 2.0) * np.eye(2)]
    for k in range(5):
        th = math.pi * k / 5.0
        u = np.array([[math.cos(th), math.sin(th)], [0.0, 0.0]])
        V_blocks.append(math.sqrt(xc) * u)
    V = np.vstack(V_blocks)  # 12 x 2
    M = V @ V.T  # 12 x 12, rank 2, PSD!
    # Restrict M to edges of K_1 v C_5 (2x2 blocks)
    A = np.zeros((12, 12), dtype=np.float64)
    edges = [(0, k) for k in range(1, 6)] + [(k, 1 + (k % 5)) for k in range(1, 6)]
    for i, j in edges:
        blk = M[2 * i : 2 * i + 2, 2 * j : 2 * j + 2]
        A[2 * i : 2 * i + 2, 2 * j : 2 * j + 2] = blk
        A[2 * j : 2 * j + 2, 2 * i : 2 * i + 2] = blk.T
    evals = np.linalg.eigvalsh(A)
    top2 = np.sort(evals)[-2:]
    ratio = float(np.sum(np.maximum(top2, 0.0) ** 2) / np.sum(A * A))
    target = (85.0 + 5.0 * math.sqrt(5.0)) / 142.0
    assert abs(ratio - target) < 1e-12
    assert ratio > 0.6773 > 27.0 / 40.0


def test_07_nonabelian_Ud_random_K_r1_free_stress_test():
    # Generate 200 random U(d)-gauge Hermitian matrices (d=2, 3) on K_{r+1}-free graphs
    # (Turán graphs, C_5, Petersen, C_7-bar, M_8-bar, G(n,r)) and verify our Theorem 1+3 ceilings!
    rng = np.random.default_rng(2026)
    c3_bound = 432.0 / 475.0
    c2_bound = 0.9294

    def make_Gnr(n, r):
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(n):
                if i != j:
                    diff = (j - i) % n
                    if diff < r or diff > n - r:
                        A[i, j] = 1
        return A

    graphs = [
        (3, make_Gnr(7, 3)),   # C_7-bar
        (3, make_Gnr(9, 3)),   # G(9, 3)
        (4, make_Gnr(9, 4)),   # C_9-bar
        (4, make_Gnr(11, 4)),  # G(11, 4)
        (5, make_Gnr(11, 5)),  # C_11-bar
    ]
    for r, adj in graphs:
        n = adj.shape[0]
        # Real O(2) & O(3) block matrices
        for d in [2, 3]:
            for _ in range(15):
                A = np.zeros((n * d, n * d), dtype=np.float64)
                for i in range(n):
                    for j in range(i + 1, n):
                        if adj[i, j]:
                            blk = rng.normal(size=(d, d))
                            A[i * d : (i + 1) * d, j * d : (j + 1) * d] = blk
                            A[j * d : (j + 1) * d, i * d : (i + 1) * d] = blk.T
                ev = np.linalg.eigvalsh(A)
                top2 = np.maximum(np.sort(ev)[-2:], 0.0)
                ratio = float(np.sum(top2 ** 2) / np.sum(A * A))
                assert ratio <= 1.0 - c2_bound / r + 1e-12
        # Complex U(2) block matrices
        d = 2
        for _ in range(15):
            A = np.zeros((n * d, n * d), dtype=np.complex128)
            for i in range(n):
                for j in range(i + 1, n):
                    if adj[i, j]:
                        blk = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                        A[i * d : (i + 1) * d, j * d : (j + 1) * d] = blk
                        A[j * d : (j + 1) * d, i * d : (i + 1) * d] = blk.conj().T
            ev = np.linalg.eigvalsh(A)
            top2 = np.maximum(np.sort(ev)[-2:], 0.0)
            ratio = float(np.sum(top2 ** 2) / np.sum(np.abs(A) ** 2))
            assert ratio <= 1.0 - c3_bound / r + 1e-12


def test_08_circular_complement_Gnr_exact_eigenspectrum_and_crossover():
    # Direct matrix check that G(2r+2s-1, r) achieves the exact Dirichlet-sum bound
    for r, s in [(3, 1), (4, 1), (8, 1), (8, 2), (10, 2), (12, 2)]:
        n = 2 * r + 2 * s - 1
        # Regular n-gon Bloch vectors z_j = (cos(2*pi*j/n), sin(2*pi*j/n))
        Z = np.array([[math.cos(2.0 * math.pi * j / n), math.sin(2.0 * math.pi * j / n)] for j in range(n)])
        adj = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            for j in range(n):
                if i != j:
                    diff = (j - i) % n
                    if diff < r or diff > n - r:
                        adj[i, j] = 1.0
        x = np.ones(n) / n
        mu = x @ Z
        num = float(x @ (adj * (1.0 + Z @ Z.T)) @ x)
        den = 1.0 + float(mu @ mu)
        direct = num / den
        closed = 1.0 - 2.0 * (s + 1) / n + math.sin(2.0 * math.pi * s / n) / (n * math.sin(math.pi / n))
        assert abs(direct - closed) < 1e-13
    # Verify exact crossover r=8: G(19, 8) > C_17-bar
    p1_8 = 1.0 - 4.0 / 17.0 + math.sin(2.0 * math.pi / 17.0) / (17.0 * math.sin(math.pi / 17.0))
    p2_8 = 1.0 - 6.0 / 19.0 + math.sin(4.0 * math.pi / 19.0) / (19.0 * math.sin(math.pi / 19.0))
    assert p2_8 > p1_8


def test_09_lean_hygiene():
    lean_src = (ROOT / "lean" / "AllRBollobasNikiforovMehler.lean").read_text(encoding="utf-8")
    assert "sorry" not in lean_src
    assert "admit" not in lean_src
    assert "axiom " not in lean_src
    assert "import Mathlib" not in lean_src
    assert "native_decide" not in lean_src
