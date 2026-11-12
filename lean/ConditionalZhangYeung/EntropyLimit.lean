import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology

namespace ConditionalZY

/-- A small eigenvalue with lambda(t)/t → a contributes -a to the
coefficient of t log t in its entropy. No entropy expansion is assumed. -/
theorem negMulLog_div_mul_log_limit (lam : ℝ → ℝ) (a : ℝ)
    (h : Tendsto (fun t => lam t / t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => Real.negMulLog (lam t) / (t * Real.log t))
      (𝓝[>] 0) (𝓝 (-a)) := by
  have hlog := ((Real.continuous_negMulLog.tendsto a).comp h).div_atBot
    Real.tendsto_log_nhdsGT_zero
  have hsum := h.neg.add hlog
  simp only [add_zero] at hsum
  apply hsum.congr'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp, ht] with t hpos hlt
  have hne : t ≠ 0 := ne_of_gt hpos
  have hlne : Real.log t ≠ 0 := ne_of_lt (Real.log_neg hpos hlt)
  let r := lam t / t
  have hr : lam t = t * r := by dsimp [r]; field_simp
  change -r + Real.negMulLog r / Real.log t = Real.negMulLog (lam t) / (t * Real.log t)
  rw [hr, Real.negMulLog_mul]
  simp only [Real.negMulLog]
  field_simp

/-- The other eigenvalue of a fixed-trace block contributes no logarithmic
singularity when its limiting value is positive. -/
theorem fixed_trace_large_eigenvalue_limit (lam : ℝ → ℝ) (a P : ℝ)
    (hP : 0 < P)
    (h : Tendsto (fun t => lam t / t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => (Real.negMulLog (P - lam t) - Real.negMulLog P) /
        (t * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := h.mul ht
  simp only [mul_zero] at hh
  have hl : Tendsto lam (𝓝[>] 0) (𝓝 0) := by
    apply hh.congr'
    filter_upwards [hp] with t hpos
    exact div_mul_cancel₀ _ (ne_of_gt hpos)
  have hPl : Tendsto (fun t => P - lam t) (𝓝[>] 0) (𝓝 P) := by
    simpa using tendsto_const_nhds.sub hl
  have hO : (fun t => Real.negMulLog (P - lam t) - Real.negMulLog P)
      =O[𝓝[>] 0] lam := by
    have hz := ((Real.hasDerivAt_negMulLog (ne_of_gt hP)).isBigO_sub).comp_tendsto hPl
    have hz' : (fun t => Real.negMulLog (P - lam t) - Real.negMulLog P)
        =O[𝓝[>] 0] (fun t => -lam t) := by
      simpa [Function.comp_def, sub_sub_cancel_left] using hz
    exact hz'.of_neg_right
  have hzero : ∀ᶠ t : ℝ in 𝓝[>] 0, t = 0 → lam t = 0 := by
    filter_upwards [hp] with t hpos heq
    exact (ne_of_gt hpos heq).elim
  have hlt : lam =O[𝓝[>] 0] (fun t : ℝ => t) :=
    Asymptotics.isBigO_of_div_tendsto_nhds hzero a h
  have hratio : Tendsto (fun t : ℝ => (t * Real.log t) / t) (𝓝[>] 0) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.congr'
    filter_upwards [hp] with t hpos
    field_simp
  have hsmall : (fun t : ℝ => t) =o[𝓝[>] 0] (fun t => t * Real.log t) :=
    Asymptotics.IsLittleO.of_tendsto_div_atBot hratio
  exact (hO.trans hlt |>.trans_isLittleO hsmall).tendsto_div_nhds_zero

/-- The entropy of an unnormalized two-eigenvalue block with fixed positive
trace has logarithmic coefficient -a, provided its small eigenvalue has
first-order coefficient a in t. -/
theorem fixed_trace_entropy_limit (lam : ℝ → ℝ) (a P : ℝ)
    (hP : 0 < P)
    (h : Tendsto (fun t => lam t / t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => (Real.negMulLog (lam t) + Real.negMulLog (P - lam t) -
        Real.negMulLog P) / (t * Real.log t)) (𝓝[>] 0) (𝓝 (-a)) := by
  have hh := (negMulLog_div_mul_log_limit lam a h).add
    (fixed_trace_large_eigenvalue_limit lam a P hP h)
  simp only [add_zero] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall fun t => by ring

/-- A first-order quotient limit implies convergence of its numerator to zero. -/
theorem tendsto_zero_of_div_tendsto (d : ℝ → ℝ) (D : ℝ)
    (h : Tendsto (fun t => d t / t) (𝓝[>] 0) (𝓝 D)) :
    Tendsto d (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := h.mul ht
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)] with t hpos
  exact div_mul_cancel₀ _ (ne_of_gt hpos)

/-- Stable rationalized formula for the small root of a qubit characteristic
polynomial. -/
noncomputable def qubitSmallRoot (P d : ℝ) : ℝ :=
  2 * d / (P + Real.sqrt (P ^ 2 - 4 * d))

theorem qubitSmallRoot_eq (P d : ℝ) (hP : 0 < P)
    (hDelta : 0 ≤ P ^ 2 - 4 * d) :
    qubitSmallRoot P d = (P - Real.sqrt (P ^ 2 - 4 * d)) / 2 := by
  have hden : P + Real.sqrt (P ^ 2 - 4 * d) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hP (Real.sqrt_nonneg _))
  have hs := Real.sq_sqrt hDelta
  unfold qubitSmallRoot
  apply (div_eq_iff hden).2
  nlinarith

/-- The determinant determines the first-order small-eigenvalue coefficient.
When d(t)/t → D, the rationalized small root divided by t tends to D/P. -/
theorem qubitSmallRoot_div_limit (d : ℝ → ℝ) (D P : ℝ) (hP : 0 < P)
    (h : Tendsto (fun t => d t / t) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun t => qubitSmallRoot P (d t) / t) (𝓝[>] 0) (𝓝 (D / P)) := by
  have hd := tendsto_zero_of_div_tendsto d D h
  have hdelta : Tendsto (fun t => P ^ 2 - 4 * d t) (𝓝[>] 0) (𝓝 (P ^ 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hd)
  have hs : Tendsto (fun t => Real.sqrt (P ^ 2 - 4 * d t))
      (𝓝[>] 0) (𝓝 P) := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_pos hP, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (P ^ 2)).comp hdelta
  have hden : Tendsto (fun t => P + Real.sqrt (P ^ 2 - 4 * d t))
      (𝓝[>] 0) (𝓝 (P + P)) := tendsto_const_nhds.add hs
  have hq : Tendsto (fun t => (2 * (d t / t)) /
      (P + Real.sqrt (P ^ 2 - 4 * d t))) (𝓝[>] 0) (𝓝 (2 * D / (P + P))) :=
    (tendsto_const_nhds.mul h).div hden
    (show P + P ≠ 0 by linarith)
  have hh : Tendsto (fun t => qubitSmallRoot P (d t) / t)
      (𝓝[>] 0) (𝓝 (2 * D / (P + P))) := by
    convert hq using 1
    funext t
    dsimp [qubitSmallRoot]
    ring
  convert hh using 1
  congr 1
  field_simp
  ring

/-- A differentiable regular entropy contribution is negligible compared
with the rank-boundary scale t log t. -/
theorem differentiable_response_div_mul_log_limit (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g 0) :
    Tendsto (fun t => (g t - g 0) / (t * Real.log t))
      (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hO : (fun t => g t - g 0) =O[𝓝[>] 0] (fun t : ℝ => t) := by
    simpa using hg.hasDerivAt.isBigO_sub.mono nhdsWithin_le_nhds
  have hratio : Tendsto (fun t : ℝ => (t * Real.log t) / t) (𝓝[>] 0) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.congr'
    filter_upwards [hp] with t hpos
    field_simp
  have hsmall : (fun t : ℝ => t) =o[𝓝[>] 0] (fun t => t * Real.log t) :=
    Asymptotics.IsLittleO.of_tendsto_div_atBot hratio
  exact (hO.trans_isLittleO hsmall).tendsto_div_nhds_zero

/-- The rank-boundary entropy coefficient of a fixed-trace qubit block
follows directly from the first-order determinant coefficient. -/
theorem qubit_entropy_from_determinant_limit (d : ℝ → ℝ) (D P : ℝ) (hP : 0 < P)
    (h : Tendsto (fun t => d t / t) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun t =>
      (Real.negMulLog (qubitSmallRoot P (d t)) +
       Real.negMulLog (P - qubitSmallRoot P (d t)) - Real.negMulLog P) /
        (t * Real.log t)) (𝓝[>] 0) (𝓝 (-(D / P))) :=
  fixed_trace_entropy_limit (fun t => qubitSmallRoot P (d t)) (D / P) P hP
    (qubitSmallRoot_div_limit d D P hP h)

end ConditionalZY
