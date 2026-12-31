#!/usr/bin/env python3
"""Numerical checks of the elementary inequalities and constants used in the proofs.

    python3 check_constants.py

Every check prints one line; the script exits with status 1 if a check fails.
The checks cover Appendix B (regret bound), its corollaries, and the constants
of the lower bounds (Appendices C to F). They do not replace the proofs: they
guard against arithmetic slips in the constants.
"""
import itertools
import math
import sys

import numpy as np

failed = []


def check(name, ok, detail=""):
    print(("ok    " if ok else "FAIL  ") + name + (f"   [{detail}]" if detail else ""))
    if not ok:
        failed.append(name)


def confidence(H, T, delta):
    """The confidence factor I of the paper."""
    return math.log(4 * H * T * math.log2(8 + 28 * T) / delta)


def c1_c2(I, T, V, kappa):
    """The coefficients of Proposition 12 for one stage."""
    c = 4 * I / (9 * T)
    Lc = math.log(1 + 1 / c)
    LV = math.log(4.5 + 3.5 * V)
    r2 = math.sqrt(2)
    C1 = ((2 * (1 + c) + 2 * r2) * Lc + (1 + 3 * r2 * kappa) * LV + math.sqrt(3 * r2 * I * LV)
          + (2 + (2 + 2 * r2) * I) / kappa + math.sqrt(I / 2) + 2 + 3 * r2)
    C2 = 4 * r2 * (1 + I) / kappa * (Lc + 1) + 14 * r2 / 9 * I * Lc + 4 * r2 * I * (1 + I) / kappa ** 2
    return C1, C2, Lc, LV


# ---------------------------------------------------------------- Lemma 7 (one-step inequality)
y = np.concatenate([np.linspace(0, 10, 200001), np.logspace(1, 12, 2000)])
check("log(1+2y) >= 2y/(1+y) for y >= 0", bool(np.all(np.log1p(2 * y) - 2 * y / (1 + y) >= -1e-15)))
d = 2 / (1 + 2 * y) - 2 / (1 + y) ** 2 - 2 * y ** 2 / ((1 + 2 * y) * (1 + y) ** 2)
check("derivative identity 2/(1+2y) - 2/(1+y)^2 = 2y^2/((1+2y)(1+y)^2)", bool(np.max(np.abs(d)) < 1e-12))

# ---------------------------------------------------------------- Lemma 9 (stability)
check("exp(-y) <= 1 - y + y^2/2 for y >= 0", bool(np.all(np.exp(-y) <= 1 - y + y ** 2 / 2 + 1e-15)))
rng = np.random.default_rng(0)
worst = 0.0
for _ in range(20000):
    lam, c, v0 = rng.uniform(0.01, 50), rng.uniform(1e-6, 0.2), rng.uniform(0, 1)
    l = lam * rng.uniform(0, 20)                              # keeps exp(-l/lam) representable
    v = (v0 + c) * math.exp(-l / lam) - c                     # claimed maximizer
    def obj(u):
        return (v0 - u) * l - lam * ((u + c) * math.log((u + c) / (v0 + c)) - u + v0)
    closed = lam * (v0 + c) * (math.exp(-l / lam) - 1 + l / lam)
    worst = max(worst, abs(obj(v) - closed), max(obj(v + h) - obj(v) for h in (-1e-4 * (v + c), 1e-4 * (v + c))))
    assert closed <= (v0 + c) * l * l / (2 * lam) + 1e-12
check("sup_v {(v0-v) l - lam B_c(v,v0)} = lam (v0+c)(e^{-l/lam} - 1 + l/lam) <= (v0+c) l^2/(2 lam)", worst < 1e-9, f"max error {worst:.1e}")

# ---------------------------------------------------------------- Lemma 8 (levels and failure probability)
ok = all(math.ceil(math.log2(1 + 3.5 * T)) + 2 <= math.log2(8 + 28 * T) + 1e-12 for T in itertools.chain(range(1, 200001), (10 ** k for k in range(6, 16))))
check("ceil(log2(1+3.5T)) + 2 <= log2(8+28T)", ok)
ok = True
for H, T, delta in itertools.product((1, 2, 7, 50, 1000), (1, 2, 3, 10, 1000, 10 ** 6, 10 ** 9), (0.9, 0.05, 1e-6)):
    I = confidence(H, T, delta)
    J = math.ceil(math.log2(1 + 3.5 * T)) + 1
    ok &= (4 * H * T * J + 2) * math.exp(-I) <= delta * (1 + 1e-12) and I > 3
check("failure probability (4HTJ+2) e^{-I} <= delta and I > 3", ok)
check("shift below every offset: 2I/(T + 3.5T) = 4I/(9T)", abs(2 / 4.5 - 4 / 9) < 1e-15)
check("T/(I j) + T/(1+j) <= 3T/2 for I > 3, j >= 1", 1 / 3 + 1 / 2 <= 1.5)

# ---------------------------------------------------------------- Lemmas 10, 11 (rank sums, weight ratio)
V = np.arange(1, 200001)
s1 = np.cumsum(1 / np.sqrt(V)); s2 = np.cumsum(1 / np.sqrt(1 + V))
check("sum_{j<=V} j^{-1/2} <= 2 sqrt(V)", bool(np.all(s1 <= 2 * np.sqrt(V))))
check("sum_{j<=V} (1+j)^{-1/2} <= 2(sqrt(1+V) - 1) <= 2 sqrt(V)", bool(np.all(s2 <= 2 * (np.sqrt(1 + V) - 1) + 1e-9) and np.all(2 * (np.sqrt(1 + V) - 1) <= 2 * np.sqrt(V))))
check("sqrt(2)(1 + 1/(2I)) <= 3/sqrt(2) for I >= 3", math.sqrt(2) * (1 + 1 / 6) <= 3 / math.sqrt(2))
check("sqrt(V(1+V)) <= sqrt(2) V and sqrt(T(1+V)) <= sqrt(2TV)", bool(np.all(np.sqrt(V * (1 + V)) <= math.sqrt(2) * V)))

# ---------------------------------------------------------------- Theorem 1 (constants for kappa = 1)
worst1 = worst2 = worst3 = worst4 = 0.0
count = 0
for H, delta in itertools.product((1, 2, 10, 100, 10 ** 4), (0.99, 0.5, 0.05, 1e-3, 1e-9)):
    for T in [2 ** k for k in range(0, 41)]:
        I = confidence(H, T, delta)
        if T < 4 * I:
            # trivial case of the proof: regret <= H T < 25 I^2 H
            assert T < 25 * I * I
            continue
        for V in sorted({1, 2, 3, 10, int(T ** 0.5), T // 2, T}):
            if V < 1:
                continue
            C1, C2, Lc, LV = c1_c2(I, T, V, 1.0)
            worst1 = max(worst1, C1 / (19 / 3 * (I + Lc + LV) + 9))
            worst2 = max(worst2, C2 / (8 * (1 + I) * (1 + I + Lc)))
            worst3 = max(worst3, C1 / (22 * I))
            worst4 = max(worst4, C2 / (25 * I * I))
            assert Lc <= I and LV <= I
            count += 1
check("C1 <= (19/3)(I + Lc + LV) + 9  (kappa = 1, T >= 4I)", worst1 <= 1, f"max ratio {worst1:.3f} over {count} cases")
check("C2 <= 8 (1+I)(1+I+Lc)", worst2 <= 1, f"max ratio {worst2:.3f}")
check("C1 <= 22 I   (Theorem 1)", worst3 <= 1, f"max ratio {worst3:.3f}")
check("C2 <= 25 I^2 (Theorem 1)", worst4 <= 1, f"max ratio {worst4:.3f}")
check("8(1+I)(1+2I) <= 25 I^2 for I >= 3", all(8 * (1 + I) * (1 + 2 * I) <= 25 * I * I for I in np.linspace(3, 500, 100000)))

# ---------------------------------------------------------------- Corollary 2
ok = True
for H, C, eps, delta in itertools.product((1, 3, 20), (2, 50, 10 ** 4), (1e-3, 0.1, 1.0), (0.05, 1e-6)):
    if eps > H or C < 2 * H:
        continue
    T = 10
    while T < 4000 * confidence(H, T, delta) ** 2 * H * C / eps ** 2:
        T *= 2
    I = confidence(H, T, delta)
    ok &= 22 * I * math.sqrt(2 * H * C / T) <= eps / 2 * (1 + 1e-12) and 25 * I * I * C / T <= eps / 2
check("T >= 4000 I^2 H C / eps^2 makes both terms of the gap bound <= eps/2", ok)

# ---------------------------------------------------------------- budgets with a squared logarithm (remark after Corollary 13)
eps = np.linspace(1e-4, 30, 300001)
xi = eps / 44
check("I Sigma/sqrt(T) <= eps/44 gives 22 x + 25 x^2 <= eps/2 + 25 eps^2/1936 <= eps for eps <= 30",
      bool(np.all(22 * xi + 25 * xi ** 2 <= eps)) and bool(np.all(np.abs(22 * xi + 25 * xi ** 2 - (eps / 2 + 25 * eps ** 2 / 1936)) < 1e-12)))
check("T >= 2000 I^2 S^2/eps^2 gives I S/sqrt(T) <= eps/44; 2000*8 = 16000, 2000*4 = 8000, 2000*2*(2+sqrt 2)^2 <= 47000",
      math.sqrt(2000) >= 44 and 2000 * 8 == 16000 and 2000 * 4 == 8000 and 2000 * 2 * (2 + math.sqrt(2)) ** 2 <= 47000)
ok = True
rng = np.random.default_rng(1)
for _ in range(20000):
    vals = rng.integers(1, 1000, size=rng.integers(1, 12)).astype(float)
    ok &= vals.sum() <= np.sqrt(vals).sum() ** 2 * (1 + 1e-12)
check("sum of counts <= (sum of square roots)^2", bool(ok))

# ---------------------------------------------------------------- Corollary 14 (kappa = sqrt(I))
w1 = w2 = 0.0
for H, delta in itertools.product((1, 2, 10, 100, 10 ** 4), (0.99, 0.5, 0.05, 1e-3, 1e-9)):
    for T in [2 ** k for k in range(0, 41)]:
        I = confidence(H, T, delta)
        if T < 4 * I:
            continue
        L = math.log(5 + 4 * T)
        for V in sorted({1, 2, 3, 10, int(T ** 0.5), T // 2, T}):
            C1, C2, Lc, LV = c1_c2(I, T, max(V, 1), math.sqrt(I))
            w1 = max(w1, C1 / (15 * math.sqrt(I) * L)); w2 = max(w2, C2 / (12 * I * L))
check("kappa = sqrt(I): C1 <= 15 sqrt(I) L and C2 <= 12 I L, L = log(5+4T)", w1 <= 1 and w2 <= 1, f"max ratios {w1:.3f}, {w2:.3f}")

# ---------------------------------------------------------------- lower bounds (Appendices C, D, F)
x = np.linspace(1e-6, 0.25, 100001)
kl = 0.5 * np.log(0.5 / (0.5 + x)) + 0.5 * np.log(0.5 / (0.5 - x))
check("kl(1/2, 1/2+x) = -(1/2) log(1-4x^2)", bool(np.max(np.abs(kl + 0.5 * np.log(1 - 4 * x ** 2))) < 1e-12))
check("-(1/2) log(1-z) <= (2/3) z for z <= 1/4  (D0 <= 128 eps^2/(3 d^2))", bool(np.all(-0.5 * np.log(1 - 4 * x ** 2) <= (2 / 3) * 4 * x ** 2 + 1e-15)))
check("kl(1/2,1/2+a) <= 4 a^2 for a <= 1/4", bool(np.all(kl <= 4 * x ** 2 + 1e-15)))
ok = all((k - 1) * math.log(1 / dl) - k * math.log(2) >= (k - 1) / 3 * math.log(1 / dl) - 1e-12
         for k in range(2, 2000) for dl in (1 / 8, 0.05, 1e-3, 1e-9))
check("(k-1) log(1/delta) - k log 2 >= (k-1)/3 log(1/delta) for k >= 2, delta <= 1/8", ok)
ok = all((M - 1) * math.log(1 / dl) - M * math.log(2) >= 5 * M / 12 * math.log(1 / dl) - 1e-12
         for M in range(4, 2000) for dl in (1 / 8, 0.05, 1e-3, 1e-9))
check("(M-1) log(1/delta) - M log 2 >= (5M/12) log(1/delta) for M >= 4, delta <= 1/8", ok)
check("branching: sqrt(2)/(sqrt(2)-1) = 2+sqrt(2) and 2 (2+sqrt(2))^2 <= 24",
      abs(math.sqrt(2) / (math.sqrt(2) - 1) - (2 + math.sqrt(2))) < 1e-12 and 2 * (2 + math.sqrt(2)) ** 2 <= 24)

# ---------------------------------------------------------------- Appendix E (Adaptive FTRL)
check("(H/2 - 1) log 2 > H/8 for H >= 4", all((H / 2 - 1) * math.log(2) > H / 8 for H in range(4, 100000)))
g = np.logspace(0, 9, 100001)
check("log(1 + 1/(2g)) >= 1/(4g) for g >= 1", bool(np.all(np.log1p(1 / (2 * g)) >= 1 / (4 * g))))
ok = all(math.exp(-2 * (T / 16) ** 2 / (T // 2)) <= math.exp(-T / 64) * (1 + 1e-12) and 5 * T / 16 - 0.5 >= T / 4 for T in range(8, 200000))
check("exp(-2(T/16)^2/floor(T/2)) <= exp(-T/64) and 5T/16 - 1/2 >= T/4 for T >= 8", ok)
check("H T/(256 eta) >= 8 T Delta iff eta Delta <= H/2048", abs(256 * 8 - 2048) == 0)
check("exp(-T/64) <= 1/8 for T >= 64 log 8", math.exp(-math.ceil(64 * math.log(8)) / 64) <= 1 / 8)

print()
if failed:
    print(f"{len(failed)} check(s) FAILED: " + "; ".join(failed))
    sys.exit(1)
print("all checks passed")
