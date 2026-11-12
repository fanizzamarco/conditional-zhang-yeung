import ConditionalZhangYeung.QuantumState

namespace ConditionalZhangYeung.QuantumCoefficients

open QuantumState
open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def massQ (I : Finset (Fin 4)) (s : Observed I) : ℚ :=
  ∑ i : Fin 6, if observedKey I i = s then SixBranch.probability i else 0

def exceptionalQ (I : Finset (Fin 4)) (s : Observed I) : ℚ :=
  if observedKey I 1 = s then 1/7 else 0

def firstQ (I : Finset (Fin 4)) (s : Observed I) : ℚ :=
  ∑ i : Fin 6, if observedKey I i = s then
    SixBranch.probability i * SixBranch.tangent i else 0

def secondQ (I : Finset (Fin 4)) (s : Observed I) : ℚ :=
  ∑ i : Fin 6, if observedKey I i = s then
    SixBranch.probability i * SixBranch.tangent i ^ 2 else 0

def varianceQ (I : Finset (Fin 4)) (s : Observed I) : ℚ :=
  if exceptionalQ I s = 0 then secondQ I s - firstQ I s ^ 2 / massQ I s else 0

def coefficientQ (I : Finset (Fin 4)) : ℚ := ∑ s : Observed I, varianceQ I s

/-- The exact coefficient table in the same dependent subsystem indexing used
by the actual physical partial trace. -/
theorem coefficient_table : ∀ i : Fin 11,
    coefficientQ (retainedBits (SixBranch.masks i)) =
      (![2/7, 34/21, 2/21, 11/7, 0, 26/21, 0, 6/7, 0, 8/7, 6/7] : Fin 11 → ℚ) i := by
  decide +kernel

/-- Every block is empty, rank-one at zero, a fixed exceptional singleton,
or strictly positive with distinct limiting eigenvalues. -/
theorem block_classification : ∀ i : Fin 11,
    ∀ s : Observed (retainedBits (SixBranch.masks i)),
    let P := massQ _ s
    let e := exceptionalQ _ s
    (P = 0 ∧ e = 0) ∨ (e = 0 ∧ 0 < P) ∨ (P = e ∧ 0 < e) ∨ (0 < e ∧ 2*e < P) := by
  decide +kernel

theorem signed_sum :
    (∑ i : Fin 11, SixBranch.entropyCoefficient i *
      coefficientQ (retainedBits (SixBranch.masks i))) = -1/21 := by
  decide +kernel

theorem empty_no_branches : ∀ i : Fin 11,
    ∀ s : Observed (retainedBits (SixBranch.masks i)),
    massQ _ s = 0 → ∀ j : Fin 6, observedKey _ j ≠ s := by
  decide +kernel

theorem singleton_only_exception : ∀ i : Fin 11,
    ∀ s : Observed (retainedBits (SixBranch.masks i)),
    massQ _ s = exceptionalQ _ s → ∀ j : Fin 6, observedKey _ j = s → j = 1 := by
  decide +kernel

theorem empty_variance : ∀ i : Fin 11,
    ∀ s : Observed (retainedBits (SixBranch.masks i)),
    massQ _ s = 0 → varianceQ _ s = 0 := by
  decide +kernel

end ConditionalZhangYeung.QuantumCoefficients
