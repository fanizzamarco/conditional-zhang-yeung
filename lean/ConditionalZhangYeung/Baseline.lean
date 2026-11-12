import ConditionalZhangYeung.QuantumCoefficients
import ConditionalZhangYeung.QubitSpectrum

namespace ConditionalZhangYeung.Baseline

open QuantumState QuantumCoefficients
open scoped BigOperators

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev Group (i : Fin 11) := Observed (retainedBits (SixBranch.masks i))
abbrev Atom (i : Fin 11) := Group i × Fin 2

def value (i : Fin 11) (s : Atom i) : ℚ :=
  if s.2 = 0 then exceptionalQ _ s.1 else massQ _ s.1 - exceptionalQ _ s.1

def index (i : Fin 11) (s : Atom i) : Fin 7 :=
  ⟨(7 * value i s).num.natAbs % 7, Nat.mod_lt _ (by decide)⟩

theorem value_eq_index : ∀ i : Fin 11, ∀ s : Atom i,
    value i s = (index i s : ℚ) / 7 := by decide +kernel

def histogram (n : Fin 7) : ℚ :=
  ∑ i : Fin 11, SixBranch.entropyCoefficient i *
    ∑ s : Atom i, if index i s = n then 1 else 0

theorem histogram_values : ∀ n : Fin 7,
    histogram n = (![-18, -4, -2, 4, 2, 0, -2] : Fin 7 → ℚ) n := by decide +kernel

def baselineSum (F : ℚ → ℝ) : ℝ :=
  ∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ) *
    ∑ s : Group i, (F (exceptionalQ _ s) + F (massQ _ s - exceptionalQ _ s))

theorem baselineSum_atoms (F : ℚ → ℝ) :
    baselineSum F = ∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ) *
      ∑ s : Atom i, F (value i s) := by
  unfold baselineSum
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Atom, Fintype.sum_prod_type, Fin.sum_univ_two, value]
  norm_num

theorem baselineSum_histogram (F : ℚ → ℝ) :
    baselineSum F = ∑ n : Fin 7, (histogram n : ℝ) * F ((n : ℚ) / 7) := by
  rw [baselineSum_atoms]
  simp_rw [value_eq_index]
  calc
    _ = ∑ i : Fin 11, ∑ n : Fin 7, (SixBranch.entropyCoefficient i : ℝ) *
        ∑ s : Atom i, if index i s = n then F ((n : ℚ) / 7) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp
    _ = ∑ n : Fin 7, ∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ) *
        ∑ s : Atom i, if index i s = n then F ((n : ℚ) / 7) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      have hc : (histogram n : ℝ) = ∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ) *
          ∑ s : Atom i, if index i s = n then 1 else 0 := by
        simp only [histogram, Rat.cast_sum, Rat.cast_mul, apply_ite,
          Rat.cast_one, Rat.cast_zero]
      rw [hc, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp

theorem baselineSum_formula (F : ℚ → ℝ) (hF : F 0 = 0) :
    baselineSum F = 4 * F (3/7) + 2 * F (4/7) - 2 * F (2/7) -
      2 * F (6/7) - 4 * F (1/7) := by
  rw [baselineSum_histogram]
  simp_rw [histogram_values]
  norm_num [Fin.sum_univ_succ, hF]
  ring

theorem scalar_entropy_baseline :
    4*Real.negMulLog ((3:ℝ)/7)+2*Real.negMulLog ((4:ℝ)/7)-
      2*Real.negMulLog ((2:ℝ)/7)-2*Real.negMulLog ((6:ℝ)/7)-
      4*Real.negMulLog ((1:ℝ)/7)=0 := by
  have l4 : Real.log (4:ℝ)=2*Real.log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1
    norm_num
  have l6 : Real.log (6:ℝ)=Real.log 2+Real.log 3 := by
    have h := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)
    norm_num at h
    exact h
  norm_num [Real.negMulLog, Real.log_div, l4, l6]
  ring

/-- The homogeneous entropy contribution of all actual marginal blocks at
zero cancels exactly in the Zhang--Yeung functional. -/
theorem entropy_baseline_zero :
    baselineSum (fun q : ℚ => Real.negMulLog (q : ℝ)) = 0 := by
  rw [baselineSum_formula _ (by simp)]
  norm_num
  exact scalar_entropy_baseline

end
end ConditionalZhangYeung.Baseline
