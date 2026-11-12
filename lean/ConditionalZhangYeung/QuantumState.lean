import QIT.Core.Pure
import QIT.Classical.CQState
import QIT.Information.Entropy.EntropyTensorPower
import QIT.Entanglement.Separable
import ConditionalZhangYeung.SixBranch
import ConditionalZhangYeung.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The six branches as quantum states

This module uses Lean-QIT's density states, pure kernels, finite ensembles,
partial traces and spectral von Neumann entropy. The five-party state below
is an actual positive trace-one matrix on five qubits, with an explicit
finite decomposition into products of five local density states.
-/

namespace ConditionalZhangYeung.QuantumState

open QIT
open scoped BigOperators NNReal ComplexOrder MatrixOrder

noncomputable section

abbrev Bit := Fin 2
abbrev Keys := ((Bit × Bit) × Bit) × Bit
abbrev FiveQubits := Keys × Bit

/-- A classical basis projector, as a Lean-QIT density state. -/
def basisState {α : Type} [Fintype α] [DecidableEq α] (a : α) : State α where
  matrix := Matrix.single a a 1
  pos := QIT.posSemidef_single a
  trace_eq_one := by simp

/-- The unnormalized real qubit amplitude `(ε t, 1)`. -/
def memoryAmplitude (ε t : ℝ) : Bit → ℂ := ![(ε*t : ℝ), 1]

lemma memory_trace (ε t : ℝ) :
    (rankOneMatrix (memoryAmplitude ε t)).trace.re = (ε*t)^2+1 := by
  simp [memoryAmplitude, rankOneMatrix_trace, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, pow_two]

lemma memory_trace_ne_zero (ε t : ℝ) :
    (rankOneMatrix (memoryAmplitude ε t)).trace.re ≠ 0 := by
  rw [memory_trace]
  positivity

/-- The normalized rank-one memory projector of the manuscript. -/
def tiltedMemory (ε t : ℝ) : State Bit :=
  State.normalizePSD (rankOneMatrix (memoryAmplitude ε t))
    (rankOneMatrix_pos _) (memory_trace_ne_zero ε t)

lemma tiltedMemory_matrix (ε t : ℝ) :
    (tiltedMemory ε t).matrix = ((ε*t)^2+1)⁻¹ •
      rankOneMatrix (memoryAmplitude ε t) := by
  simp only [tiltedMemory, State.normalizePSD_matrix, memory_trace]

theorem tiltedMemory_explicit (ε t : ℝ) :
    (tiltedMemory ε t).matrix =
      !![((ε^2*t^2/(1+ε^2*t^2) : ℝ) : ℂ), ((ε*t/(1+ε^2*t^2) : ℝ) : ℂ);
        ((ε*t/(1+ε^2*t^2) : ℝ) : ℂ), ((1/(1+ε^2*t^2) : ℝ) : ℂ)] := by
  rw [tiltedMemory_matrix, show (ε*t)^2+1 = 1+ε^2*t^2 by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [memoryAmplitude, rankOneMatrix_apply, Matrix.smul_apply,
      Complex.real_smul, div_eq_mul_inv, pow_two] <;> ring

/-- Branch 1 has output `|0⟩`; the others have the given real tangent. -/
def memory (ε : ℝ) (i : Fin 6) : State Bit :=
  if i = 1 then basisState 0
  else tiltedMemory ε (SixBranch.tangent i : ℝ)

/-- Rational probabilities read as nonnegative real weights. -/
def weight (i : Fin 6) : ℝ≥0 := if i = 0 then 2/7 else 1/7

lemma weight_sum : (∑ i : Fin 6, weight i) = 1 := by
  norm_num [weight, Fin.sum_univ_succ]

lemma weight_eq_probability (i : Fin 6) :
    (weight i : ℝ) = (SixBranch.probability i : ℝ) := by
  fin_cases i <;> norm_num [weight, SixBranch.probability]

theorem basisState_prod {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a : α) (b : β) :
    (basisState a).prod (basisState b) = basisState (a,b) := by
  apply State.ext
  exact (QIT.single_prod_eq_kronecker_single a a b b).symm

theorem basisState_reindex {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a : α) (e : α ≃ β) :
    (basisState a).reindex e = basisState (e a) := by
  apply State.ext
  ext i j
  simp [State.reindex, basisState, Matrix.single_apply]

theorem reindex_prod {α β γ δ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (ρ : State α) (σ : State β) (e : α ≃ γ) (f : β ≃ δ) :
    (ρ.prod σ).reindex (e.prodCongr f) = (ρ.reindex e).prod (σ.reindex f) := by
  apply State.ext
  rfl

theorem reindex_trans {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (ρ : State α) (e : α ≃ β) (f : β ≃ γ) :
    ρ.reindex (e.trans f) = (ρ.reindex e).reindex f := by
  apply State.ext
  rfl

def swapRight {α β γ : Type} : ((α × β) × γ) ≃ ((α × γ) × β) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; rfl
  right_inv := by rintro ⟨⟨a,c⟩,b⟩; rfl

theorem reindex_swapRight {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (ρ : State α) (σ : State β) (τ : State γ) :
    ((ρ.prod σ).prod τ).reindex swapRight = (ρ.prod τ).prod σ := by
  apply State.ext
  ext i j
  simp only [State.reindex_matrix, State.prod, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.kronecker]
  dsimp [swapRight]
  ring

/-- Physical bit j of the corresponding manuscript string. -/
def branchBit (i : Fin 6) (j : Fin 4) : Bit :=
  ⟨(SixBranch.key i / 2^j.val)%2, Nat.mod_lt _ (by decide)⟩

/-- A product of five local states, with a fixed association of tensor factors. -/
def product5 (a b c d q : State Bit) : State FiveQubits :=
  (((a.prod b).prod c).prod d).prod q

def branchState (ε : ℝ) (i : Fin 6) : State FiveQubits :=
  product5 (basisState (branchBit i 0)) (basisState (branchBit i 1))
    (basisState (branchBit i 2)) (basisState (branchBit i 3)) (memory ε i)

def branchKeys (i : Fin 6) : Keys :=
  (((branchBit i 0,branchBit i 1),branchBit i 2),branchBit i 3)

theorem branchState_eq (ε : ℝ) (i : Fin 6) :
    branchState ε i = (basisState (branchKeys i)).prod (memory ε i) := by
  unfold branchState product5 branchKeys
  rw [basisState_prod, basisState_prod, basisState_prod]

theorem five_qubits_dimension : Fintype.card FiveQubits = 32 := by decide

/-- The actual finite ensemble of six five-qubit product states. -/
def ensemble (ε : ℝ) : Ensemble (Fin 6) FiveQubits where
  probs := weight
  weights_sum := weight_sum
  states := branchState ε

/-- The actual density matrix of the six-state family. -/
def witness (ε : ℝ) : State FiveQubits := (ensemble ε).averageState

theorem witness_positive (ε : ℝ) : (witness ε).matrix.PosSemidef :=
  (witness ε).pos

theorem witness_trace_one (ε : ℝ) : (witness ε).matrix.trace = 1 :=
  (witness ε).trace_eq_one

theorem witness_matrix (ε : ℝ) :
    (witness ε).matrix =
      ∑ i : Fin 6, weight i • (branchState ε i).matrix := by
  rfl

/-- Full five-party separability means a finite convex decomposition into
products of five local density states, rather than only bipartite separability. -/
def IsFullySeparable5 (ρ : State FiveQubits) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ≥0) (hp : (∑ i, p i) = 1)
    (a b c d q : Fin n → State Bit),
    ρ = (⟨p, hp, fun i => product5 (a i) (b i) (c i) (d i) (q i)⟩ :
      Ensemble (Fin n) FiveQubits).averageState

theorem witness_fully_separable (ε : ℝ) : IsFullySeparable5 (witness ε) := by
  refine ⟨6, weight, weight_sum,
    (fun i => basisState (branchBit i 0)),
    (fun i => basisState (branchBit i 1)),
    (fun i => basisState (branchBit i 2)),
    (fun i => basisState (branchBit i 3)), memory ε, rfl⟩

/-- The memory marginal is an actual partial trace in Lean-QIT. -/
def memoryMarginal (ε : ℝ) : State Bit := (witness ε).marginalB

/-- Its von Neumann entropy uses the library's spectral definition (bits). -/
def witnessEntropy (ε : ℝ) : ℝ := (witness ε).vonNeumann

def memoryEntropy (ε : ℝ) : ℝ := (memoryMarginal ε).vonNeumann

/-- Keeping an explicit classical record of each preparation branch. -/
def recordedEnsemble (ε : ℝ) : Ensemble (Fin 6) Bit where
  probs := weight
  weights_sum := weight_sum
  states := memory ε

theorem memoryMarginal_eq_average (ε : ℝ) :
    memoryMarginal ε = (recordedEnsemble ε).averageState := by
  apply State.ext
  ext q q'
  simp only [memoryMarginal, State.marginalB_matrix, witness_matrix,
    QIT.partialTraceA, Ensemble.averageState_matrix, recordedEnsemble,
    Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  have h : QIT.partialTraceA (branchState ε i).matrix = (memory ε i).matrix := by
    exact State.partialTraceA_prod _ _
  exact congrArg (fun M => weight i • M q q') h

/-- Convert the chosen nested product of four bits to its coordinate function. -/
def keysEquivBits : Keys ≃ (Fin 4 → Bit) where
  toFun k := ![k.1.1.1,k.1.1.2,k.1.2,k.2]
  invFun f := (((f 0,f 1),f 2),f 3)
  left_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl
  right_inv := by intro f; funext j; fin_cases j <;> rfl

abbrev Observed (I : Finset (Fin 4)) := {j : Fin 4 // j ∈ I} → Bit
abbrev Hidden (I : Finset (Fin 4)) := {j : Fin 4 // j ∉ I} → Bit

def splitKeys (I : Finset (Fin 4)) : Keys ≃ Observed I × Hidden I :=
  keysEquivBits.trans
    (Equiv.piEquivPiSubtypeProd (fun j : Fin 4 => j ∈ I) (fun _ => Bit))

def splitForTrace (I : Finset (Fin 4)) : FiveQubits ≃ (Observed I × Bit) × Hidden I :=
  ((splitKeys I).prodCongr (Equiv.refl Bit)).trans swapRight

def observedKey (I : Finset (Fin 4)) (i : Fin 6) : Observed I :=
  (splitKeys I (branchKeys i)).1

def hiddenKey (I : Finset (Fin 4)) (i : Fin 6) : Hidden I :=
  (splitKeys I (branchKeys i)).2

/-- Actual physical marginal on the selected classical bits and the memory:
relabel the tensor factors, then take the quantum partial trace. -/
def subsetMarginal (ε : ℝ) (I : Finset (Fin 4)) : State (Observed I × Bit) :=
  ((witness ε).reindex (splitForTrace I)).marginalA

theorem branch_reindex (ε : ℝ) (I : Finset (Fin 4)) (i : Fin 6) :
    (branchState ε i).reindex (splitForTrace I) =
      ((basisState (observedKey I i)).prod (memory ε i)).prod
        (basisState (hiddenKey I i)) := by
  rw [branchState_eq]
  unfold splitForTrace
  rw [reindex_trans, reindex_prod, basisState_reindex]
  change ((basisState (observedKey I i,hiddenKey I i)).prod (memory ε i)).reindex
    swapRight = _
  rw [← basisState_prod, reindex_swapRight]

/-- Taking a physical partial trace of an individual product branch drops
exactly the hidden classical factors. -/
theorem branch_marginal (ε : ℝ) (I : Finset (Fin 4)) (i : Fin 6) :
    ((branchState ε i).reindex (splitForTrace I)).marginalA =
      (basisState (observedKey I i)).prod (memory ε i) := by
  rw [branch_reindex]
  apply State.ext
  exact State.partialTraceB_prod _ _

def subsetEnsemble (ε : ℝ) (I : Finset (Fin 4)) :
    Ensemble (Fin 6) (Observed I × Bit) where
  probs := weight
  weights_sum := weight_sum
  states i := (basisState (observedKey I i)).prod (memory ε i)

theorem subsetMarginal_eq_average (ε : ℝ) (I : Finset (Fin 4)) :
    subsetMarginal ε I = (subsetEnsemble ε I).averageState := by
  apply State.ext
  ext x y
  simp only [subsetMarginal, State.marginalA_matrix, State.reindex_matrix,
    witness_matrix, QIT.partialTraceB, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, State.reindex_matrix, Ensemble.averageState_matrix,
    subsetEnsemble]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  have h := congrArg State.matrix (branch_marginal ε I i)
  exact congrArg (fun M => weight i • M x y) h

/-- The actual conditional entropy profile, in bits. -/
def conditionalProfile (ε : ℝ) (I : Finset (Fin 4)) : ℝ :=
  (subsetMarginal ε I).vonNeumann - memoryEntropy ε

def retainedBits (mask : Nat) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => Nat.land mask (2^j.val) ≠ 0)

/-- Every entry is the entropy of an actual physical subsystem marginal. -/
def entropyProfile (ε : ℝ) (mask : Fin 16) : ℝ :=
  (subsetMarginal ε (retainedBits mask.val)).vonNeumann

def physicalConditionalProfile (ε : ℝ) (mask : Fin 16) : ℝ :=
  entropyProfile ε mask - memoryEntropy ε

/-- Quantum-conditioned Zhang--Yeung on the concrete five-qubit state (bits). -/
def quantumZY (ε : ℝ) : ℝ := ConditionalZY.zy (physicalConditionalProfile ε)

/-- The common memory entropy cancels by the checked coefficient identity. -/
theorem quantumZY_eq_entropy_functional (ε : ℝ) :
    quantumZY ε = ConditionalZY.zy (entropyProfile ε) := by
  exact ConditionalZY.zy_sub_constant (entropyProfile ε) (memoryEntropy ε)

/-- The same actual-state functional in the natural units of the analytic proof. -/
def quantumZYNats (ε : ℝ) : ℝ := Real.log 2 * quantumZY ε

/-- The subnormalized qubit block at a particular observed classical string. -/
def marginalBlock (ε : ℝ) (I : Finset (Fin 4)) (s : Observed I) : QIT.CMatrix Bit :=
  ∑ i : Fin 6, if observedKey I i = s then weight i • (memory ε i).matrix else 0

theorem marginalBlock_positive (ε : ℝ) (I : Finset (Fin 4)) (s : Observed I) :
    (marginalBlock ε I s).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  split_ifs
  · exact (memory ε i).pos.smul (NNReal.coe_nonneg (weight i))
  · exact Matrix.PosSemidef.zero

theorem subsetMarginal_matrix_apply (ε : ℝ) (I : Finset (Fin 4))
    (x y : Observed I × Bit) :
    (subsetMarginal ε I).matrix x y =
      ∑ i : Fin 6, if observedKey I i = x.1 ∧ observedKey I i = y.1 then
        weight i • (memory ε i).matrix x.2 y.2 else 0 := by
  rw [subsetMarginal_eq_average]
  simp [Ensemble.averageState_matrix, subsetEnsemble, State.prod, basisState,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.sum_apply, Matrix.smul_apply]

theorem subsetMarginal_blockDiagonal (ε : ℝ) (I : Finset (Fin 4)) :
    ((subsetMarginal ε I).reindex (Equiv.prodComm (Observed I) Bit)).matrix =
      Matrix.blockDiagonal (marginalBlock ε I) := by
  ext x y
  rcases x with ⟨q,s⟩
  rcases y with ⟨q',s'⟩
  simp only [State.reindex_matrix, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, subsetMarginal_matrix_apply, Matrix.blockDiagonal_apply]
  dsimp only [Prod.swap]
  by_cases h : s = s'
  · subst s'
    simp only [and_self, ite_true, marginalBlock, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬(observedKey I i = s ∧ observedKey I i = s') := by
      rintro ⟨h₁,h₂⟩
      exact h (h₁.symm.trans h₂)
    simp [hn]

/-- Spectrum of the actual subsystem marginal is the union of the spectra
of the computed subnormalized qubit blocks. -/
theorem subsetMarginal_spectrum (ε : ℝ) (I : Finset (Fin 4)) :
    QIT.eigenvalueMultiset
      (((subsetMarginal ε I).reindex (Equiv.prodComm (Observed I) Bit)).pos.isHermitian) =
      Finset.univ.val.bind (fun s : Observed I =>
        QIT.eigenvalueMultiset (marginalBlock_positive ε I s).isHermitian) := by
  rw [QIT.eigenvalueMultiset_eq_of_eq (subsetMarginal_blockDiagonal ε I)
    _ (QIT.blockDiagonal_isHermitian _ (fun s => (marginalBlock_positive ε I s).isHermitian))]
  exact QIT.eigenvalueMultiset_blockDiagonal _ _

/-- Actual subsystem von Neumann entropy as the sum of block spectral entropies.
No entropy expansion or remainder estimate is used in this identity. -/
theorem subsetMarginal_entropy_blocks (ε : ℝ) (I : Finset (Fin 4)) :
    (subsetMarginal ε I).vonNeumann =
      -((Finset.univ.val.bind (fun s : Observed I =>
        QIT.eigenvalueMultiset (marginalBlock_positive ε I s).isHermitian)).map
          QIT.xlog2).sum := by
  rw [← QIT.State.vonNeumann_reindex (subsetMarginal ε I)
    (Equiv.prodComm (Observed I) Bit)]
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset, subsetMarginal_spectrum]

def groupMass (I : Finset (Fin 4)) (s : Observed I) : ℝ :=
  ∑ i : Fin 6, if observedKey I i = s then (weight i : ℝ) else 0

def exceptionMass (I : Finset (Fin 4)) (s : Observed I) : ℝ :=
  if observedKey I 1 = s then 1/7 else 0

def groupU (I : Finset (Fin 4)) (s : Observed I) (t : ℝ) : ℝ :=
  ∑ i : Fin 6, if observedKey I i = s then
    (weight i : ℝ) * (SixBranch.tangent i : ℝ)^2 /
      (1+t*(SixBranch.tangent i : ℝ)^2) else 0

def groupV (I : Finset (Fin 4)) (s : Observed I) (t : ℝ) : ℝ :=
  ∑ i : Fin 6, if observedKey I i = s then
    (weight i : ℝ) * (SixBranch.tangent i : ℝ) /
      (1+t*(SixBranch.tangent i : ℝ)^2) else 0

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem weightedMemory_explicit (ε : ℝ) (i : Fin 6) :
    weight i • (memory ε i).matrix =
      ( !![((if i = 1 then (weight i : ℝ) else 0) + ε^2 *
          ((weight i : ℝ) * (SixBranch.tangent i : ℝ)^2 /
            (1+ε^2*(SixBranch.tangent i : ℝ)^2)) : ℝ),
        (ε * ((weight i : ℝ) * (SixBranch.tangent i : ℝ) /
            (1+ε^2*(SixBranch.tangent i : ℝ)^2)) : ℝ);
        (ε * ((weight i : ℝ) * (SixBranch.tangent i : ℝ) /
            (1+ε^2*(SixBranch.tangent i : ℝ)^2)) : ℝ),
        ((weight i : ℝ) - (if i = 1 then (weight i : ℝ) else 0) - ε^2 *
          ((weight i : ℝ) * (SixBranch.tangent i : ℝ)^2 /
            (1+ε^2*(SixBranch.tangent i : ℝ)^2)) : ℝ)] : Matrix Bit Bit ℝ).map Complex.ofReal := by
  by_cases hi : i = 1
  · subst i
    ext q q'
    fin_cases q <;> fin_cases q' <;>
      norm_num [memory, basisState, weight, SixBranch.tangent, Matrix.smul_apply,
        NNReal.smul_def, Matrix.map_apply]
  · have hd : (1+ε^2*(SixBranch.tangent i : ℝ)^2) ≠ 0 := by positivity
    have hdC : (1+(ε : ℂ)^2*(SixBranch.tangent i : ℂ)^2) ≠ 0 := by
      exact_mod_cast hd
    rw [memory, ite_eq_right hi, tiltedMemory_explicit]
    ext q q'
    fin_cases q <;> fin_cases q' <;>
      simp [hi, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, Matrix.map_apply]
      <;> push_cast <;> field_simp [hdC] <;> ring

/-- The CQ entropy identity is a theorem of the imported quantum library. -/
theorem recorded_entropy (ε : ℝ) :
    (recordedEnsemble ε).cqState.vonNeumann =
      -(∑ i : Fin 6, QIT.xlog2 (weight i : ℝ)) +
      ∑ i : Fin 6, (weight i : ℝ) * (memory ε i).vonNeumann := by
  exact QIT.State.cqState_vonNeumann (recordedEnsemble ε)

end
end ConditionalZhangYeung.QuantumState
