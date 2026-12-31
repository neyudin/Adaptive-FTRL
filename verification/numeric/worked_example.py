#!/usr/bin/env python3
"""The first updates of Algorithm 1 in two small games (Appendix A.3).

    python3 worked_example.py

Stochastic game (Figure 1): the player chooses L or R; after L a fair coin
gives a private signal and the second stage has only forced moves e1 (heads),
e2 (tails) and e3 (after R).

Deterministic game: continue or exit with three stages and exit loss 1/2.
"""
import math

T, delta, H, kappa = 10 ** 4, 0.05, 2, 1.0
I = math.log(4 * H * T * math.log2(8 + 28 * T) / delta)
c = 4 * I / (9 * T)
print(f"I = {I:.4f}, c = {c:.3e}")


def scale(V):
    return math.sqrt((1 + V) / T)


def offset(r, n):
    return (kappa + 2 * I * r) / (1 / r + r * n)


# ---- episode 1: uniform play, L, heads, loss 1 at e1
q1 = 0.5
r = scale(0)
g1 = offset(r, 0.0)
phat1 = 1 / (q1 + g1)
print(f"episode 1: r = {r:.4f}, eta = {r:.4f}, g = {g1:.5f}, phat(L) = phat(e1) = {phat1:.4f}")
r2 = scale(1)
lam2 = 1 / r2 + r2 * phat1
print(f"after episode 1: r = {r2:.5f}, lambda(L) = lambda(e1) = {lam2:.4f}, eta = {1 / lam2:.6f}")

# ---- plan of episode 2: q(e1) = q(L) = m minimizes G m + lambda2 [B_c(m,1/2) for L and for e1]
G = phat1                      # estimated loss of e1
m = (0.5 + c) * math.exp(-G / (2 * lam2)) - c
print(f"plan of episode 2: log((m+c)/(0.5+c)) = {-G / (2 * lam2):.6f}, q2(L) = {m:.4f}")

# ---- episode 2: L, tails
gL = offset(r2, phat1)
phatL = 1 / (m + gL)
nL = phat1 + phatL
print(f"episode 2: g(L) = {gL:.5f}, phat(L) = {phatL:.4f}, n3(L) = {nL:.4f}")
ge2 = offset(r2, 0.0)
phate2 = 1 / (m + ge2)
r3 = scale(2)
lam_e1_new = 1 / r3 + r3 * phat1
lam_e2_new = 1 / r3 + r3 * phate2
print(f"without pooling: e2 is new, g(e2) = {ge2:.5f}, phat(e2) = {phate2:.4f}, r(stage 2) = {r3:.5f}")
print(f"   lambda(e1): {lam2:.2f} -> {lam_e1_new:.2f} (increment {lam_e1_new - lam2:.2f}), lambda(e2) = {lam_e2_new:.2f}")
gp = offset(r2, phat1)
print(f"with pooling: label (2, L) is visited again, g = {gp:.5f}, n3(2, L) = {phat1 + 1 / (m + gp):.4f}, scale stays {r2:.5f}")


# ---------------------------------------------------------------------------
# Deterministic game: continue or exit, H = 3, exit loss 1/2 (all stages, pooled labels)
# ---------------------------------------------------------------------------
H, Delta = 3, 0.5
I = math.log(4 * H * T * math.log2(8 + 28 * T) / delta)
c = 4 * I / (9 * T)
print(f"\ncontinue or exit, H = 3: I = {I:.4f}, c = {c:.3e}")
# episode 1: uniform play; the player continues at stage 1 and exits at stage 2
q_c1, q_x2 = 0.5, 0.25            # masses of 'continue at 1' and 'exit at 2' (also of the forced move after it)
r = scale(0)
g = offset(r, 0.0)
p_c1, p_x2 = 1 / (q_c1 + g), 1 / (q_x2 + g)
G3 = Delta * p_x2                 # estimated loss of the label (3, exit at 2)
print(f"episode 1: g = {g:.5f}, phat(continue 1) = {p_c1:.4f}, phat(exit 2) = phat(3, exit 2) = {p_x2:.4f}, G(3, exit 2) = {G3:.4f}")
r2 = scale(1)
lam_c1, lam_x2 = 1 / r2 + r2 * p_c1, 1 / r2 + r2 * p_x2
print(f"weights after episode 1: lambda(continue 1) = {lam_c1:.2f}, lambda(exit 2) = lambda(3, exit 2) = {lam_x2:.2f}")
# plan of episode 2: only the mass m of 'exit at 2' moves; it carries two labels
m = (q_x2 + c) * math.exp(-G3 / (2 * lam_x2)) - c
print(f"plan of episode 2: q2(exit 2) = {m:.4f}, q2(continue 2) = {q_c1 - m:.4f}, "
      f"probability of continuing at stage 2 = {(q_c1 - m) / q_c1:.4f}")
