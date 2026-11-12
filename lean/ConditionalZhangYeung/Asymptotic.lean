import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ConditionalZY

/-- The scalar step in the analytic counterexample. The remainder bound is
an explicit hypothesis; no statement about matrix entropy is assumed implicitly. -/
theorem negative_of_log_remainder_bound
    (f : ℝ → ℝ) (C ε : ℝ)
    (hε : 0 < ε)
    (hsmall : ε < Real.exp (-(21 * C + 1) / 2))
    (hrem : |f ε - ε ^ 2 * Real.log (ε ^ 2) / 21| ≤ C * ε ^ 2) :
    f ε < 0 := by
  have hlogε : Real.log ε < -(21 * C + 1) / 2 :=
    (Real.log_lt_iff_lt_exp hε).2 hsmall
  have hlog : Real.log (ε ^ 2) < -(21 * C + 1) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hcoefficient : Real.log (ε ^ 2) / 21 + C < 0 := by
    linarith
  have hupper : f ε - ε ^ 2 * Real.log (ε ^ 2) / 21 ≤ C * ε ^ 2 :=
    (le_abs_self _).trans hrem
  calc
    f ε ≤ ε ^ 2 * Real.log (ε ^ 2) / 21 + C * ε ^ 2 := by linarith
    _ = ε ^ 2 * (Real.log (ε ^ 2) / 21 + C) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hε) hcoefficient

/-- Any locally bounded quadratic remainder gives a punctured positive interval
of negativity. This is the implication used after the entropy expansion. -/
theorem exists_negative_interval_of_log_remainder_bound
    (f : ℝ → ℝ) (C δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hrem : ∀ ε, 0 < ε → ε < δ₀ →
      |f ε - ε ^ 2 * Real.log (ε ^ 2) / 21| ≤ C * ε ^ 2) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → f ε < 0 := by
  refine ⟨min δ₀ (Real.exp (-(21 * C + 1) / 2)),
    lt_min hδ₀ (Real.exp_pos _), ?_⟩
  intro ε hε hεδ
  exact negative_of_log_remainder_bound f C ε hε
    (lt_of_lt_of_le hεδ (min_le_right _ _))
    (hrem ε hε (lt_of_lt_of_le hεδ (min_le_left _ _)))

end ConditionalZY
