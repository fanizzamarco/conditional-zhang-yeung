import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ConditionalZY

/-- Subsets of ABCD use bit masks: A=1, B=2, C=4, D=8. -/
def zy (h : Fin 16 → ℝ) : ℝ :=
  -2*h 1 - 2*h 2 - h 4 + 3*h 3 + 3*h 5 + 3*h 6 +
  h 9 + h 10 - h 12 - 4*h 7 - h 11

/-- Conditional mutual information, for the specified subset masks. -/
def cmi (h : Fin 16 → ℝ) (ac bc c abc : Fin 16) : ℝ :=
  h ac + h bc - h c - h abc

theorem zy_cmi_expansion (h : Fin 16 → ℝ) (h0 : h 0 = 0) :
    zy h = 2*cmi h 5 6 4 7 + cmi h 3 6 2 7 + cmi h 3 5 1 7 +
      cmi h 9 10 8 11 + cmi h 4 8 0 12 - cmi h 1 2 0 3 := by
  simp only [zy, cmi, h0]
  ring

/-- The coefficient sum vanishes: a common conditioning entropy cancels. -/
theorem zy_sub_constant (h : Fin 16 → ℝ) (q : ℝ) :
    zy (fun i => h i - q) = zy h := by
  unfold zy
  ring

def modular (a b c d : ℝ) (i : Fin 16) : ℝ :=
  (if i.val % 2 = 1 then a else 0) +
  (if i.val / 2 % 2 = 1 then b else 0) +
  (if i.val / 4 % 2 = 1 then c else 0) +
  (if i.val / 8 % 2 = 1 then d else 0)

/-- Balance removes all singleton modular shifts. -/
theorem zy_add_modular (h : Fin 16 → ℝ) (a b c d : ℝ) :
    zy (fun i => h i + modular a b c d i) = zy h := by
  norm_num [zy, modular, Fin.coe_ofNat_eq_mod]
  ring

/-- Complementary entropy functional, in the same fixed convention. -/
def complementaryZY (h : Fin 16 → ℝ) : ℝ :=
  -2*h 14 - 2*h 13 - h 11 + 3*h 12 + 3*h 10 + 3*h 9 +
  h 6 + h 5 - h 3 - 4*h 8 - h 4

/-- Algebraic purification identity. The complement entropy relation is an
explicit premise, not a postulated theorem about density matrices. -/
theorem purification_identity (h k : Fin 16 → ℝ)
    (hp : ∀ i : Fin 16, k i = h (15 - i) - h 15) :
    zy k = complementaryZY h := by
  simp only [zy, hp]
  change -2*(h 14-h 15)-2*(h 13-h 15)-(h 11-h 15)+3*(h 12-h 15)+
    3*(h 10-h 15)+3*(h 9-h 15)+(h 6-h 15)+(h 5-h 15)-(h 3-h 15)-
    4*(h 8-h 15)-(h 4-h 15) = complementaryZY h
  unfold complementaryZY
  ring

end ConditionalZY
