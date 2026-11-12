import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation

/-!
# The exact six-branch calculation

All data below are rational. Bits are encoded by `A + 2*B + 4*C + 8*D`.
Branch 1 is the exceptional memory output |0>; the other outputs are
(epsilon*t |0> + |1>)/sqrt(1+epsilon^2*t^2).

The theorems compute the marginal weighted variances from these six
branches. They do not postulate a variance table or an entropy expansion.
`decide` constructs kernel-checked proofs; `native_decide` is not used.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ConditionalZhangYeung.SixBranch

open scoped BigOperators

def key : Fin 6 → Nat := ![2, 4, 6, 7, 11, 14]

def probability : Fin 6 → ℚ := ![2/7, 1/7, 1/7, 1/7, 1/7, 1/7]

def tangent : Fin 6 → ℚ := ![1, 0, -2, 0, 2, 2]

def masks : Fin 11 → Nat := ![1, 2, 4, 3, 5, 6, 9, 10, 12, 7, 11]

def entropyCoefficient : Fin 11 → ℚ := ![-2, -2, -1, 3, 3, 3, 1, 1, -1, -4, -1]

def mass (mask assignment : Nat) : ℚ :=
  ∑ i : Fin 6, if Nat.land (key i) mask = assignment then probability i else 0

def firstMoment (mask assignment : Nat) : ℚ :=
  ∑ i : Fin 6,
    if Nat.land (key i) mask = assignment then probability i * tangent i else 0

def secondMoment (mask assignment : Nat) : ℚ :=
  ∑ i : Fin 6,
    if Nat.land (key i) mask = assignment then probability i * tangent i ^ 2 else 0

/-- A block containing the exceptional output is either a fixed singleton
or nonsingular at epsilon=0, so it has no epsilon^2 log(epsilon^2) term.
Empty groups have all moments zero and contribute zero as well. -/
def blockVariance (mask assignment : Nat) : ℚ :=
  if Nat.land 4 mask = assignment then 0
  else secondMoment mask assignment - firstMoment mask assignment ^ 2 / mass mask assignment

def varianceCoefficient (mask : Nat) : ℚ :=
  ∑ assignment : Fin 16, blockVariance mask assignment.val

theorem probabilities_sum_to_one : (∑ i : Fin 6, probability i) = 1 := by decide +kernel

theorem probabilities_positive : ∀ i : Fin 6, 0 < probability i := by decide +kernel

theorem variance_table :
    ∀ i : Fin 11, varianceCoefficient (masks i) =
      (![2/7, 34/21, 2/21, 11/7, 0, 26/21, 0, 6/7, 0, 8/7, 6/7] : Fin 11 → ℚ) i := by
  decide +kernel

theorem signed_variance_sum :
    (∑ i : Fin 11, entropyCoefficient i * varianceCoefficient (masks i)) = -1/21 := by
  decide +kernel

/-- A ⟂ C | B, in the division-free form of the finite probability identity. -/
theorem A_independent_C_given_B :
    ∀ a b c : Fin 2,
      mass 7 (a.val + 2*b.val + 4*c.val) * mass 2 (2*b.val) =
        mass 3 (a.val + 2*b.val) * mass 6 (2*b.val + 4*c.val) := by
  decide +kernel

/-- C ⟂ D | B, again with no division by a potentially zero probability. -/
theorem C_independent_D_given_B :
    ∀ b c d : Fin 2,
      mass 14 (2*b.val + 4*c.val + 8*d.val) * mass 2 (2*b.val) =
        mass 6 (2*b.val + 4*c.val) * mass 10 (2*b.val + 8*d.val) := by
  decide +kernel

theorem entropy_coefficients_sum_zero :
    (∑ i : Fin 11, entropyCoefficient i) = 0 := by decide +kernel

theorem entropy_coefficients_balanced :
    ∀ bit : Fin 4,
      (∑ i : Fin 11,
        if Nat.land (masks i) (2 ^ bit.val) = 0 then 0 else entropyCoefficient i) = 0 := by
  decide +kernel

end ConditionalZhangYeung.SixBranch
