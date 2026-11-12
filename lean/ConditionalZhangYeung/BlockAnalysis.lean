import ConditionalZhangYeung.EntropyLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

open Filter Topology

namespace ConditionalZY

noncomputable section

/-- Determinant of a trace-P qubit block whose upper diagonal is e+tU(t)
and whose off-diagonal is sqrt(t)V(t). -/
def blockDet (P e : ℝ) (U V : ℝ → ℝ) (t : ℝ) : ℝ :=
  (e + t * U t) * (P - e - t * U t) - t * (V t) ^ 2

def blockLow (P d : ℝ) : ℝ := (P - Real.sqrt (P ^ 2 - 4 * d)) / 2

def blockHigh (P d : ℝ) : ℝ := (P + Real.sqrt (P ^ 2 - 4 * d)) / 2

/-- The natural-log spectral entropy of the two explicit roots. -/
def blockEntropy (P e : ℝ) (U V : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.negMulLog (blockLow P (blockDet P e U V t)) +
  Real.negMulLog (blockHigh P (blockDet P e U V t))

theorem blockDet_rankOne_div_limit (P : ℝ) (U V : ℝ → ℝ)
    (hU : DifferentiableAt ℝ U 0) (hV : DifferentiableAt ℝ V 0) :
    Tendsto (fun t => blockDet P 0 U V t / t) (𝓝[>] 0)
      (𝓝 (P * U 0 - (V 0) ^ 2)) := by
  have hu : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
    hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv : Tendsto V (𝓝[>] 0) (𝓝 (V 0)) :=
    hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => P) (𝓝[>] 0) (𝓝 P) := tendsto_const_nhds
  have hh := (hu.mul (hc.sub (ht.mul hu))).sub (hv.pow 2)
  have hh' : Tendsto (fun t => U t * (P - t * U t) - (V t) ^ 2)
      (𝓝[>] 0) (𝓝 (P * U 0 - (V 0) ^ 2)) := by
    simpa [mul_comm] using hh
  apply hh'.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)] with t hpos
  have htne : t ≠ 0 := ne_of_gt (show (0 : ℝ) < t from hpos)
  unfold blockDet
  field_simp [htne]
  ring

theorem blockEntropy_rankOne_at_zero (P : ℝ) (U V : ℝ → ℝ) (hP : 0 < P) :
    blockEntropy P 0 U V 0 = Real.negMulLog P := by
  simp [blockEntropy, blockDet, blockLow, blockHigh, Real.sqrt_sq_eq_abs, abs_of_pos hP]

/-- A rank-one block has entropy coefficient equal to minus its weighted
variance. This follows from its determinant, not from an assumed entropy expansion. -/
theorem blockEntropy_rankOne_limit (P : ℝ) (U V : ℝ → ℝ) (hP : 0 < P)
    (hU : DifferentiableAt ℝ U 0) (hV : DifferentiableAt ℝ V 0) :
    Tendsto (fun t => (blockEntropy P 0 U V t - blockEntropy P 0 U V 0) /
      (t * Real.log t)) (𝓝[>] 0) (𝓝 (-(U 0 - (V 0) ^ 2 / P))) := by
  let d := blockDet P 0 U V
  have hd := blockDet_rankOne_div_limit P U V hU hV
  have hmain := qubit_entropy_from_determinant_limit d
    (P * U 0 - (V 0) ^ 2) P hP hd
  have hd0 := tendsto_zero_of_div_tendsto d (P * U 0 - (V 0) ^ 2) hd
  have hDelta : Tendsto (fun t => P ^ 2 - 4 * d t) (𝓝[>] 0) (𝓝 (P ^ 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hd0)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ P ^ 2 - 4 * d t :=
    hDelta.eventually_const_le (sq_pos_of_pos hP)
  have hvalue : -((P * U 0 - (V 0) ^ 2) / P) = -(U 0 - (V 0) ^ 2 / P) := by
    field_simp
  rw [hvalue] at hmain
  apply hmain.congr'
  filter_upwards [hpos] with t hdisc
  rw [qubitSmallRoot_eq P (d t) hP hdisc]
  rw [blockEntropy_rankOne_at_zero P U V hP]
  unfold blockEntropy blockLow blockHigh
  rw [show P - (P - Real.sqrt (P ^ 2 - 4 * d t)) / 2 =
    (P + Real.sqrt (P ^ 2 - 4 * d t)) / 2 by ring]

/-- Away from a repeated eigenvalue and the rank boundary, the block entropy
is differentiable in t. -/
theorem blockEntropy_differentiableAt (P e : ℝ) (U V : ℝ → ℝ)
    (he : 0 < e) (heP : 2 * e < P)
    (hU : DifferentiableAt ℝ U 0) (hV : DifferentiableAt ℝ V 0) :
    DifferentiableAt ℝ (blockEntropy P e U V) 0 := by
  have hd : DifferentiableAt ℝ (blockDet P e U V) 0 := by
    unfold blockDet
    fun_prop
  have hdelta : P ^ 2 - 4 * blockDet P e U V 0 = (P - 2 * e) ^ 2 := by
    simp only [blockDet, zero_mul, add_zero, sub_zero]
    ring
  have hsep : 0 < P - 2 * e := sub_pos.mpr heP
  have hDelta : 0 < P ^ 2 - 4 * blockDet P e U V 0 := by
    rw [hdelta]
    exact sq_pos_of_pos hsep
  have hs : DifferentiableAt ℝ
      (fun t => Real.sqrt (P ^ 2 - 4 * blockDet P e U V t)) 0 :=
    ((differentiableAt_const (P ^ 2)).sub (hd.const_mul 4)).sqrt (ne_of_gt hDelta)
  have hlo : blockLow P (blockDet P e U V 0) = e := by
    unfold blockLow
    rw [hdelta, Real.sqrt_sq_eq_abs, abs_of_pos hsep]
    ring
  have hhi : blockHigh P (blockDet P e U V 0) = P - e := by
    unfold blockHigh
    rw [hdelta, Real.sqrt_sq_eq_abs, abs_of_pos hsep]
    ring
  have hld : DifferentiableAt ℝ (fun t => blockLow P (blockDet P e U V t)) 0 := by
    unfold blockLow
    exact ((differentiableAt_const P).sub hs).div_const 2
  have hhd : DifferentiableAt ℝ (fun t => blockHigh P (blockDet P e U V t)) 0 := by
    unfold blockHigh
    exact ((differentiableAt_const P).add hs).div_const 2
  have hlne : blockLow P (blockDet P e U V 0) ≠ 0 := by rw [hlo]; exact ne_of_gt he
  have hhne : blockHigh P (blockDet P e U V 0) ≠ 0 := by rw [hhi]; linarith
  exact ((Real.differentiableAt_negMulLog hlne).comp 0 hld).add
    ((Real.differentiableAt_negMulLog hhne).comp 0 hhd)

/-- Mixed exceptional blocks contribute no leading t log t singularity. -/
theorem blockEntropy_positive_limit (P e : ℝ) (U V : ℝ → ℝ)
    (he : 0 < e) (heP : 2 * e < P)
    (hU : DifferentiableAt ℝ U 0) (hV : DifferentiableAt ℝ V 0) :
    Tendsto (fun t => (blockEntropy P e U V t - blockEntropy P e U V 0) /
      (t * Real.log t)) (𝓝[>] 0) (𝓝 0) :=
  differentiable_response_div_mul_log_limit _
    (blockEntropy_differentiableAt P e U V he heP hU hV)

end

end ConditionalZY
