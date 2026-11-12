import QIT.Information.Entropy.EntropyTensorPower
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace ConditionalZhangYeung.QubitSpectrum

open QIT Matrix Polynomial
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- The two roots of a real trace/determinant quadratic. -/
def rootPlus (P D : ℝ) : ℝ := (P + Real.sqrt (P^2 - 4*D))/2
def rootMinus (P D : ℝ) : ℝ := (P - Real.sqrt (P^2 - 4*D))/2

lemma roots_sum (P D : ℝ) : rootPlus P D + rootMinus P D = P := by
  unfold rootPlus rootMinus
  ring

lemma roots_product (P D : ℝ) (hdisc : 0 ≤ P^2 - 4*D) :
    rootPlus P D * rootMinus P D = D := by
  unfold rootPlus rootMinus
  nlinarith [Real.sq_sqrt hdisc]

/-- The actual characteristic polynomial of any two-by-two matrix having the
specified real trace and determinant factors at its quadratic-formula roots. -/
theorem charpoly_factor (M : Matrix (Fin 2) (Fin 2) ℂ) (P D : ℝ)
    (htrace : M.trace = (P : ℂ)) (hdet : M.det = (D : ℂ))
    (hdisc : 0 ≤ P^2 - 4*D) :
    M.charpoly = (X - C (rootPlus P D : ℂ)) *
      (X - C (rootMinus P D : ℂ)) := by
  rw [Matrix.charpoly_fin_two, htrace, hdet]
  have hs : (rootPlus P D : ℂ) + (rootMinus P D : ℂ) = (P : ℂ) := by
    exact_mod_cast roots_sum P D
  have hp : (rootPlus P D : ℂ) * (rootMinus P D : ℂ) = (D : ℂ) := by
    exact_mod_cast roots_product P D hdisc
  rw [← hs, ← hp, map_add, map_mul]
  ring

/-- Recover the real spectral multiset from an actual characteristic-polynomial
factorization; no eigenvalues or entropy formula are assumed. -/
theorem eigenvalueMultiset_pair (ρ : State (Fin 2)) (r s : ℝ)
    (hchar : ρ.matrix.charpoly = (X - C (r : ℂ)) * (X - C (s : ℂ))) :
    eigenvalueMultiset ρ.pos.isHermitian = (r ::ₘ s ::ₘ 0 : Multiset ℝ) := by
  apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ)) (RCLike.ofReal_injective (K := ℂ))
  unfold eigenvalueMultiset
  rw [Multiset.map_map]
  rw [← ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues, hchar]
  rw [Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
  simp

lemma neg_xlog2 (x : ℝ) : -QIT.xlog2 x = Real.negMulLog x / Real.log 2 := by
  by_cases hx : x = 0
  · simp [hx, QIT.xlog2, Real.negMulLog]
  · simp [QIT.xlog2, QIT.log2, Real.negMulLog, hx]
    ring

/-- QIT's spectral von Neumann entropy, in bits, equals the two scalar entropy
contributions determined by the characteristic polynomial. -/
theorem vonNeumann_of_charpoly_pair (ρ : State (Fin 2)) (r s : ℝ)
    (hchar : ρ.matrix.charpoly = (X - C (r : ℂ)) * (X - C (s : ℂ))) :
    ρ.vonNeumann = (Real.negMulLog r + Real.negMulLog s) / Real.log 2 := by
  rw [State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    eigenvalueMultiset_pair ρ r s hchar]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero]
  rw [neg_add, neg_xlog2, neg_xlog2, add_div]

/-- A normalized qubit state has the familiar binary entropy expression in its
real determinant, proved from QIT's actual matrix spectrum. -/
theorem vonNeumann_qubit (ρ : State (Fin 2)) (D : ℝ)
    (hdet : ρ.matrix.det = (D : ℂ)) (hdisc : 0 ≤ 1 - 4*D) :
    ρ.vonNeumann =
      (Real.negMulLog (rootPlus 1 D) + Real.negMulLog (rootMinus 1 D)) /
        Real.log 2 := by
  apply vonNeumann_of_charpoly_pair
  exact charpoly_factor ρ.matrix 1 D (by simpa using ρ.trace_eq_one) hdet (by simpa using hdisc)


/-- Homogeneous natural-log entropy of a Hermitian matrix. On a normalized
positive state it is exactly QIT's von Neumann entropy times `log 2`. -/
def hEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (M : CMatrix α) (hM : M.IsHermitian) : ℝ :=
  ((eigenvalueMultiset hM).map Real.negMulLog).sum

lemma negMulLog_eq (x : ℝ) : Real.negMulLog x = Real.log 2 * (-QIT.xlog2 x) := by
  rw [neg_xlog2]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem hEntropy_state {α : Type*} [Fintype α] [DecidableEq α] (ρ : State α) :
    hEntropy ρ.matrix ρ.pos.isHermitian = Real.log 2 * ρ.vonNeumann := by
  rw [hEntropy, State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  generalize eigenvalueMultiset ρ.pos.isHermitian = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [negMulLog_eq, ih]
    ring

/-- Orthogonal classical blocks contribute additively to homogeneous entropy. -/
theorem hEntropy_blockDiagonal {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (M : ι → CMatrix α) (hM : ∀ i, (M i).IsHermitian) :
    hEntropy (Matrix.blockDiagonal M) (QIT.blockDiagonal_isHermitian M hM) =
      ∑ i, hEntropy (M i) (hM i) := by
  unfold hEntropy
  rw [QIT.eigenvalueMultiset_blockDiagonal, Multiset.map_bind, Multiset.sum_bind]
  exact (Finset.sum_eq_multiset_sum _ _).symm

/-- The characteristic polynomial determines the entropy of a qubit block,
including singular or subnormalized positive blocks. -/
theorem hEntropy_qubit (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (P D : ℝ) (htrace : M.trace = (P : ℂ)) (hdet : M.det = (D : ℂ))
    (hdisc : 0 ≤ P^2-4*D) :
    hEntropy M hM = Real.negMulLog (rootPlus P D) + Real.negMulLog (rootMinus P D) := by
  have hchar := charpoly_factor M P D htrace hdet hdisc
  have heig : eigenvalueMultiset hM =
      (rootPlus P D ::ₘ rootMinus P D ::ₘ 0 : Multiset ℝ) := by
    apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ))
      (RCLike.ofReal_injective (K := ℂ))
    unfold eigenvalueMultiset
    rw [Multiset.map_map, ← hM.roots_charpoly_eq_eigenvalues, hchar]
    rw [Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    simp
  rw [hEntropy, heig]
  simp


/-- A real symmetric two-by-two block, in the matrix convention of the state. -/
def realBlock (u v w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(u : ℂ), (w : ℂ); (w : ℂ), (v : ℂ)]

lemma realBlock_hermitian (u v w : ℝ) : (realBlock u v w).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realBlock, Matrix.conjTranspose_apply]

lemma realBlock_trace (u v w : ℝ) : (realBlock u v w).trace = ((u+v : ℝ) : ℂ) := by
  simp [realBlock, Matrix.trace, Fin.sum_univ_two]

lemma realBlock_det (u v w : ℝ) : (realBlock u v w).det = ((u*v-w^2 : ℝ) : ℂ) := by
  simp [realBlock, Matrix.det_fin_two]
  ring

/-- Explicit homogeneous entropy for every real symmetric qubit block.
The Hermitian spectral theorem supplies its eigenvalues. -/
theorem hEntropy_realBlock (u v w : ℝ) :
    hEntropy (realBlock u v w) (realBlock_hermitian u v w) =
      Real.negMulLog (rootPlus (u+v) (u*v-w^2)) +
      Real.negMulLog (rootMinus (u+v) (u*v-w^2)) := by
  apply hEntropy_qubit
  · exact realBlock_trace u v w
  · exact realBlock_det u v w
  · nlinarith [sq_nonneg (u-v), sq_nonneg w]


theorem hEntropy_eq_of_eq {α : Type*} [Fintype α] [DecidableEq α]
    {M N : QIT.CMatrix α} (hM : M.IsHermitian) (hN : N.IsHermitian) (h : M = N) :
    hEntropy M hM = hEntropy N hN := by
  subst h
  rfl

/-- A real diagonal Hermitian block has the sum of its scalar entropies. -/
theorem hEntropy_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (hD : (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian) :
    hEntropy (Matrix.diagonal fun i => (d i : ℂ)) hD = ∑ i, Real.negMulLog (d i) := by
  rw [hEntropy, QIT.eigenvalueMultiset_diagonal_ofReal, Multiset.map_map]
  exact (Finset.sum_eq_multiset_sum _ _).symm

theorem hEntropy_realBlock_zero_offdiag (u v : ℝ) :
    hEntropy (realBlock u v 0) (realBlock_hermitian u v 0) =
      Real.negMulLog u + Real.negMulLog v := by
  have hmat : realBlock u v 0 = Matrix.diagonal (fun i : Fin 2 => ((![u,v] i : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realBlock]
  have hd : (Matrix.diagonal (fun i : Fin 2 => ((![u,v] i : ℝ) : ℂ))).IsHermitian := by
    rw [← hmat]
    exact realBlock_hermitian u v 0
  rw [hEntropy_eq_of_eq (realBlock_hermitian u v 0) hd hmat, hEntropy_diagonal]
  simp [Fin.sum_univ_two]

end
end ConditionalZhangYeung.QubitSpectrum
