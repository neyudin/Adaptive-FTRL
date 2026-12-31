import AdaptiveFTRL.Regression

/-!
# Fitted slopes in the three horizon sweeps

Entries are the episode counts in the two tables of Appendix H. Each
statement gives the exact exponent, before rounding for display. The
unused cells at the ends of shorter columns are excluded from the fit.
The observations are data, so the claims concern the reported budgets,
not the probability of reaching the target in another run.
-/

namespace AdaptiveFTRL.Regression

noncomputable section
set_option autoImplicit false

theorem early_reach_balanced :
    exponent 1 ![2000, 4000, 16000, 128000, 512000] (21/10) := by
  apply certify 1 (by decide) ![3, 4, 6, 9, 11] (12/5)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem early_adaptive_ftrl :
    exponent 1 ![8000, 64000, 256000, 2048000, 8192000] (5/2) := by
  apply certify 1 (by decide) ![5, 8, 10, 13, 15] (26/5)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem early_ixomd :
    exponent 1 ![2000, 4000, 8000, 256000, 1024000] (12/5) := by
  apply certify 1 (by decide) ![3, 4, 5, 10, 12] (2)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem early_balanced_ftrl :
    exponent 1 ![1000, 2000, 16000, 256000, 512000] (5/2) := by
  apply certify 1 (by decide) ![2, 3, 6, 10, 11] (7/5)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem late_reach_balanced :
    exponent 1 ![2000, 4000, 16000, 32000, 128000] (3/2) := by
  apply certify 1 (by decide) ![3, 4, 6, 7, 9] (14/5)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem late_adaptive_ftrl :
    exponent 1 ![16000, 64000, 512000, 2048000, 8192000] (23/10) := by
  apply certify 1 (by decide) ![6, 8, 11, 13, 15] (6)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem late_ixomd :
    exponent 1 ![4000, 16000, 64000, 256000, 2048000] (11/5) := by
  apply certify 1 (by decide) ![4, 6, 8, 10, 13] (19/5)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem late_balanced_ftrl :
    exponent 1 ![1000, 2000, 8000, 32000, 128000] (9/5) := by
  apply certify 1 (by decide) ![2, 3, 5, 7, 9] (8/5)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem chain_terminal :
    exponent 2 ![2000, 4000, 8000, 16000, 32000, 128000] (8/7) := by
  apply certify 2 (by decide) ![3, 4, 5, 6, 7, 9] (59/21)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem chain_reach_balanced :
    exponent 2 ![16000, 64000, 512000, 4096000] (27/10) := by
  apply certify 2 (by decide) ![6, 8, 11, 14] (57/10)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem chain_adaptive_ftrl :
    exponent 2 ![64000, 256000, 512000, 2048000, 8192000] (17/10) := by
  apply certify 2 (by decide) ![8, 10, 11, 13, 15] (8)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem chain_ixomd :
    exponent 2 ![32000, 256000, 2048000, 16384000] (3) := by
  apply certify 2 (by decide) ![7, 10, 13, 16] (7)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem chain_balanced_ftrl :
    exponent 2 ![8000, 64000, 256000, 4096000] (29/10) := by
  apply certify 2 (by decide) ![5, 8, 10, 14] (49/10)
  · decide
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

end
end AdaptiveFTRL.Regression
