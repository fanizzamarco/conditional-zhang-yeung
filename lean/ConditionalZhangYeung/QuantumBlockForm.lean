import ConditionalZhangYeung.QuantumState
import ConditionalZhangYeung.QubitSpectrum
import ConditionalZhangYeung.BlockAnalysis
import Mathlib.Tactic.FunProp

namespace ConditionalZhangYeung.QuantumState

open QIT QubitSpectrum
open scoped BigOperators NNReal ComplexOrder MatrixOrder
noncomputable section

lemma exceptionMass_eq_sum (I : Finset (Fin 4)) (s : Observed I) :
    exceptionMass I s = ∑ i : Fin 6,
      if observedKey I i = s then (if i = 1 then (weight i : ℝ) else 0) else 0 := by
  have hterm : ∀ i : Fin 6,
      (if observedKey I i = s then (if i = 1 then (weight i : ℝ) else 0) else 0) =
      if i = 1 then exceptionMass I s else 0 := by
    intro i
    by_cases hi : i = 1
    · subst i
      norm_num [weight, exceptionMass]
    · simp [hi]
  simp_rw [hterm]
  simp

/-- The physical partial-trace block is the concrete two-by-two matrix used
in the scalar determinant analysis. -/
theorem marginalBlock_explicit (ε : ℝ) (I : Finset (Fin 4)) (s : Observed I) :
    marginalBlock ε I s =
      realBlock (exceptionMass I s + ε^2 * groupU I s (ε^2))
        (groupMass I s - exceptionMass I s - ε^2 * groupU I s (ε^2))
        (ε * groupV I s (ε^2)) := by
  rw [exceptionMass_eq_sum]
  unfold marginalBlock groupMass groupU groupV
  simp_rw [weightedMemory_explicit]
  ext q q'
  fin_cases q <;> fin_cases q'
  all_goals
    simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.map_apply, Matrix.zero_apply]
    dsimp [realBlock]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : observedKey I i = s <;> simp [h]

/-- A physical marginal block has the fixed classical probability as trace. -/
theorem marginalBlock_trace (ε : ℝ) (I : Finset (Fin 4)) (s : Observed I) :
    (marginalBlock ε I s).trace = ((groupMass I s : ℝ) : ℂ) := by
  rw [marginalBlock_explicit, realBlock_trace]
  congr 1
  ring

/-- Its determinant as a scalar function of the squared perturbation. -/
def blockDeterminant (I : Finset (Fin 4)) (s : Observed I) (t : ℝ) : ℝ :=
  (exceptionMass I s + t*groupU I s t)*
    (groupMass I s-exceptionMass I s-t*groupU I s t) - t*(groupV I s t)^2

theorem marginalBlock_det (ε : ℝ) (I : Finset (Fin 4)) (s : Observed I) :
    (marginalBlock ε I s).det = ((blockDeterminant I s (ε^2) : ℝ) : ℂ) := by
  rw [marginalBlock_explicit, realBlock_det]
  congr 1
  unfold blockDeterminant
  ring

theorem marginalBlock_zero_of_mass_zero (ε : ℝ) (I : Finset (Fin 4))
    (s : Observed I) (hP : groupMass I s = 0) : marginalBlock ε I s = 0 := by
  apply (marginalBlock_positive ε I s).trace_eq_zero_iff.mp
  rw [marginalBlock_trace, hP]
  rfl

theorem differentiableAt_groupU_zero (I : Finset (Fin 4)) (s : Observed I) :
    DifferentiableAt ℝ (groupU I s) 0 := by
  unfold groupU
  apply DifferentiableAt.fun_sum
  intro i _
  by_cases h : observedKey I i = s
  · simp only [h, ite_true]
    fun_prop (disch := norm_num)
  · simp only [h, ite_false]
    fun_prop

theorem differentiableAt_groupV_zero (I : Finset (Fin 4)) (s : Observed I) :
    DifferentiableAt ℝ (groupV I s) 0 := by
  unfold groupV
  apply DifferentiableAt.fun_sum
  intro i _
  by_cases h : observedKey I i = s
  · simp only [h, ite_true]
    fun_prop (disch := norm_num)
  · simp only [h, ite_false]
    fun_prop

theorem marginalBlock_hEntropy (ε : ℝ) (I : Finset (Fin 4)) (s : Observed I) :
    hEntropy (marginalBlock ε I s) (marginalBlock_positive ε I s).isHermitian =
      ConditionalZY.blockEntropy (groupMass I s) (exceptionMass I s)
        (groupU I s) (groupV I s) (ε^2) := by
  have hreal := hEntropy_realBlock
    (exceptionMass I s + ε^2*groupU I s (ε^2))
    (groupMass I s-exceptionMass I s-ε^2*groupU I s (ε^2))
    (ε*groupV I s (ε^2))
  have heq := marginalBlock_explicit ε I s
  have heigen := QIT.eigenvalueMultiset_eq_of_eq heq
    (marginalBlock_positive ε I s).isHermitian
    (realBlock_hermitian _ _ _)
  unfold hEntropy at *
  rw [heigen, hreal]
  have hs : (exceptionMass I s + ε^2*groupU I s (ε^2)) +
      (groupMass I s-exceptionMass I s-ε^2*groupU I s (ε^2)) = groupMass I s := by ring
  have hd : (exceptionMass I s + ε^2*groupU I s (ε^2)) *
      (groupMass I s-exceptionMass I s-ε^2*groupU I s (ε^2)) -
      (ε*groupV I s (ε^2))^2 =
        ConditionalZY.blockDet (groupMass I s) (exceptionMass I s)
          (groupU I s) (groupV I s) (ε^2) := by
    unfold ConditionalZY.blockDet
    ring
  rw [hs, hd]
  unfold ConditionalZY.blockEntropy ConditionalZY.blockLow ConditionalZY.blockHigh
    rootPlus rootMinus
  ring

theorem marginalBlock_sqrt_hEntropy (t : ℝ) (ht : 0 ≤ t)
    (I : Finset (Fin 4)) (s : Observed I) :
    hEntropy (marginalBlock (Real.sqrt t) I s)
      (marginalBlock_positive (Real.sqrt t) I s).isHermitian =
      ConditionalZY.blockEntropy (groupMass I s) (exceptionMass I s)
        (groupU I s) (groupV I s) t := by
  rw [marginalBlock_hEntropy, Real.sq_sqrt ht]

/-- Natural-log entropy of the actual partial-trace marginal is the sum of
homogeneous entropies of its unnormalized qubit blocks. -/
theorem subsetMarginal_hEntropy_blocks (ε : ℝ) (I : Finset (Fin 4)) :
    Real.log 2 * (subsetMarginal ε I).vonNeumann =
      ∑ s : Observed I, hEntropy (marginalBlock ε I s)
        (marginalBlock_positive ε I s).isHermitian := by
  rw [← QIT.State.vonNeumann_reindex (subsetMarginal ε I)
    (Equiv.prodComm (Observed I) Bit), ← hEntropy_state]
  have hEq := subsetMarginal_blockDiagonal ε I
  have hHerm := QIT.blockDiagonal_isHermitian (marginalBlock ε I)
    (fun s => (marginalBlock_positive ε I s).isHermitian)
  have hEntropyEq := QIT.eigenvalueMultiset_eq_of_eq hEq
    (((subsetMarginal ε I).reindex (Equiv.prodComm (Observed I) Bit)).pos.isHermitian) hHerm
  change ((QIT.eigenvalueMultiset _).map Real.negMulLog).sum = _
  rw [hEntropyEq]
  exact hEntropy_blockDiagonal _ _

end
end ConditionalZhangYeung.QuantumState
