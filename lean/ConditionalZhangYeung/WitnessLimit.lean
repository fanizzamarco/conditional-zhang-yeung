import ConditionalZhangYeung.QuantumCoefficients
import ConditionalZhangYeung.QuantumBlockForm
import ConditionalZhangYeung.Baseline
import ConditionalZhangYeung.BlockAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter Topology

namespace ConditionalZhangYeung.WitnessLimit
noncomputable section

/-- A finite linear entropy functional inherits the sum of its logarithmic
coefficients. This lemma keeps the actual functions as inputs. -/
theorem finite_signed_response_limit {α : Type*} [Fintype α]
    (f : α → ℝ → ℝ) (c a : α → ℝ)
    (h : ∀ i, Tendsto (fun t => (f i t - f i 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (a i))) :
    Tendsto (fun t => ((∑ i, c i*f i t) - ∑ i, c i*f i 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (∑ i, c i*a i)) := by
  have hh := tendsto_finsetSum Finset.univ (fun i _ => (h i).const_mul (c i))
  apply hh.congr'
  exact Eventually.of_forall fun t => by
    simp only [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- A positive coefficient of t log t forces negativity on a punctured
right neighborhood. In particular this applies to the exact coefficient 1/21. -/
theorem negative_interval_of_positive_log_ratio (f : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a)
    (h : Tendsto (fun t => f t/(t*Real.log t)) (𝓝[>] 0) (𝓝 a)) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → f t < 0 := by
  have hratio : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t/(t*Real.log t) :=
    h.eventually_const_lt ha
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0 := by
    filter_upwards [hratio,hpos,hlt] with t hr hp ht
    have hd : t*Real.log t < 0 := mul_neg_of_pos_of_neg hp (Real.log_neg hp ht)
    rcases (div_pos_iff.mp hr) with hsame | hsame
    · exact (not_lt_of_ge hd.le hsame.2).elim
    · exact hsame.1
  rcases Metric.mem_nhdsWithin_iff.mp hneg with ⟨δ,hδ,hsub⟩
  refine ⟨δ,hδ,?_⟩
  intro t hp ht
  exact hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hp] using ht, hp⟩


/-- The rational finite block-entry sums are differentiable at the classical
point; every denominator is one there. -/
theorem finite_rational_sum_differentiableAt {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (a b : α → ℝ) :
    DifferentiableAt ℝ (fun t => ∑ i, if p i then a i/(1+t*b i) else 0) 0 := by
  apply DifferentiableAt.fun_sum
  intro i _
  by_cases hi : p i
  · simp only [hi, ↓reduceIte]
    apply DifferentiableAt.div
    · exact differentiableAt_const _
    · exact (differentiableAt_const (1 : ℝ)).add (differentiableAt_id.mul_const _)
    · norm_num
  · simp only [hi, ↓reduceIte]
    exact differentiableAt_const _


open QuantumState QuantumCoefficients

lemma groupU_differentiableAt (I : Finset (Fin 4)) (s : Observed I) :
    DifferentiableAt ℝ (groupU I s) 0 := by
  exact finite_rational_sum_differentiableAt
    (fun i => observedKey I i = s)
    (fun i => (weight i : ℝ)*(SixBranch.tangent i : ℝ)^2)
    (fun i => (SixBranch.tangent i : ℝ)^2)

lemma groupV_differentiableAt (I : Finset (Fin 4)) (s : Observed I) :
    DifferentiableAt ℝ (groupV I s) 0 := by
  exact finite_rational_sum_differentiableAt
    (fun i => observedKey I i = s)
    (fun i => (weight i : ℝ)*(SixBranch.tangent i : ℝ))
    (fun i => (SixBranch.tangent i : ℝ)^2)

lemma groupMass_cast (I : Finset (Fin 4)) (s : Observed I) :
    groupMass I s = (massQ I s : ℝ) := by
  unfold groupMass massQ
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · exact weight_eq_probability i
  · norm_num

lemma exceptionMass_cast (I : Finset (Fin 4)) (s : Observed I) :
    exceptionMass I s = (exceptionalQ I s : ℝ) := by
  unfold exceptionMass exceptionalQ
  split_ifs <;> push_cast <;> rfl

lemma groupU_zero (I : Finset (Fin 4)) (s : Observed I) :
    groupU I s 0 = (secondQ I s : ℝ) := by
  unfold groupU secondQ
  push_cast
  simp only [zero_mul, add_zero, div_one]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [weight_eq_probability]
    norm_cast
  · norm_num

lemma groupV_zero (I : Finset (Fin 4)) (s : Observed I) :
    groupV I s 0 = (firstQ I s : ℝ) := by
  unfold groupV firstQ
  push_cast
  simp only [zero_mul, add_zero, div_one]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [weight_eq_probability]
    norm_cast
  · norm_num


def groupEntropy (I : Finset (Fin 4)) (s : Observed I) (t : ℝ) : ℝ :=
  ConditionalZY.blockEntropy (groupMass I s) (exceptionMass I s)
    (groupU I s) (groupV I s) t

def groupVariance (I : Finset (Fin 4)) (s : Observed I) : ℝ :=
  if exceptionMass I s = 0 then groupU I s 0 - (groupV I s 0)^2/groupMass I s else 0

lemma groupVariance_cast (I : Finset (Fin 4)) (s : Observed I) :
    groupVariance I s = (varianceQ I s : ℝ) := by
  unfold groupVariance varianceQ
  rw [exceptionMass_cast, groupMass_cast, groupU_zero, groupV_zero]
  by_cases he : exceptionalQ I s = 0
  · simp only [he, Rat.cast_zero, ↓reduceIte]
    norm_cast
  · have he' : (exceptionalQ I s : ℝ) ≠ 0 := by exact_mod_cast he
    simp [he, he']

lemma groupEntropy_rankOne_limit (I : Finset (Fin 4)) (s : Observed I)
    (he : exceptionMass I s = 0) (hP : 0 < groupMass I s) :
    Tendsto (fun t => (groupEntropy I s t - groupEntropy I s 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (-groupVariance I s)) := by
  simpa only [groupEntropy, groupVariance, he, ↓reduceIte] using
    ConditionalZY.blockEntropy_rankOne_limit (groupMass I s) (groupU I s) (groupV I s)
      hP (groupU_differentiableAt I s) (groupV_differentiableAt I s)

lemma groupEntropy_positive_limit (I : Finset (Fin 4)) (s : Observed I)
    (he : 0 < exceptionMass I s) (hP : 2*exceptionMass I s < groupMass I s) :
    Tendsto (fun t => (groupEntropy I s t - groupEntropy I s 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (-groupVariance I s)) := by
  simpa only [groupEntropy, groupVariance, ne_of_gt he, ↓reduceIte, neg_zero] using
    ConditionalZY.blockEntropy_positive_limit (groupMass I s) (exceptionMass I s)
      (groupU I s) (groupV I s) he hP
      (groupU_differentiableAt I s) (groupV_differentiableAt I s)


lemma groupUV_zero_of_only_exception (I : Finset (Fin 4)) (s : Observed I)
    (h : ∀ i : Fin 6, observedKey I i = s → i = 1) :
    groupU I s = (fun _ => 0) ∧ groupV I s = (fun _ => 0) := by
  constructor <;> funext t
  · unfold groupU
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : observedKey I i = s
    · have heq := h i hi
      subst i
      norm_num [SixBranch.tangent]
    · simp [hi]
  · unfold groupV
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : observedKey I i = s
    · have heq := h i hi
      subst i
      norm_num [SixBranch.tangent]
    · simp [hi]

lemma groupEntropy_fixed_limit (I : Finset (Fin 4)) (s : Observed I)
    (hU : groupU I s = (fun _ => 0)) (hV : groupV I s = (fun _ => 0)) :
    Tendsto (fun t => (groupEntropy I s t - groupEntropy I s 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (-groupVariance I s)) := by
  have hc : ∀ t, groupEntropy I s t = groupEntropy I s 0 := by
    intro t
    simp [groupEntropy, ConditionalZY.blockEntropy, ConditionalZY.blockDet, hU, hV]
  have hv : groupVariance I s = 0 := by
    simp [groupVariance, hU, hV]
  simp only [hc, sub_self, zero_div, hv, neg_zero]
  exact tendsto_const_nhds

/-- Every actual group falls in one of the four exact finite cases, so its
logarithmic entropy coefficient follows with no asymptotic premise. -/
theorem all_groupEntropy_limits (i : Fin 11)
    (s : Observed (retainedBits (SixBranch.masks i))) :
    Tendsto (fun t =>
      (groupEntropy _ s t - groupEntropy _ s 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (-(varianceQ _ s : ℝ))) := by
  rw [← groupVariance_cast]
  rcases block_classification i s with hempty | hrank | hsingle | hpositive
  · have honly : ∀ j : Fin 6, observedKey _ j = s → j = 1 := by
      intro j hj
      exact (empty_no_branches i s hempty.1 j hj).elim
    obtain ⟨hU,hV⟩ := groupUV_zero_of_only_exception _ s honly
    exact groupEntropy_fixed_limit _ s hU hV
  · apply groupEntropy_rankOne_limit
    · rw [exceptionMass_cast]
      exact_mod_cast hrank.1
    · rw [groupMass_cast]
      exact_mod_cast hrank.2
  · obtain ⟨hU,hV⟩ := groupUV_zero_of_only_exception _ s
      (singleton_only_exception i s hsingle.1)
    exact groupEntropy_fixed_limit _ s hU hV
  · apply groupEntropy_positive_limit
    · rw [exceptionMass_cast]
      exact_mod_cast hpositive.1
    · rw [exceptionMass_cast, groupMass_cast]
      exact_mod_cast hpositive.2


def subsystemEntropy (i : Fin 11) (t : ℝ) : ℝ :=
  ∑ s : Observed (retainedBits (SixBranch.masks i)), groupEntropy _ s t

theorem subsystemEntropy_limit (i : Fin 11) :
    Tendsto (fun t => (subsystemEntropy i t - subsystemEntropy i 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (-(coefficientQ (retainedBits (SixBranch.masks i)) : ℝ))) := by
  have hh := finite_signed_response_limit
    (fun s : Observed (retainedBits (SixBranch.masks i)) => groupEntropy _ s)
    (fun _ => 1) (fun s => -(varianceQ _ s : ℝ)) (all_groupEntropy_limits i)
  simp only [one_mul] at hh
  simpa [subsystemEntropy, coefficientQ, Rat.cast_sum, Finset.sum_neg_distrib] using hh

def spectralZY (t : ℝ) : ℝ :=
  ∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ)*subsystemEntropy i t

/-- The full signed block entropy has the exact logarithmic coefficient 1/21. -/
theorem spectralZY_centered_limit :
    Tendsto (fun t => (spectralZY t - spectralZY 0)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (1/21 : ℝ)) := by
  have hh := finite_signed_response_limit subsystemEntropy
    (fun i => (SixBranch.entropyCoefficient i : ℝ))
    (fun i => -(coefficientQ (retainedBits (SixBranch.masks i)) : ℝ))
    subsystemEntropy_limit
  have hs : (∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ)*
      (coefficientQ (retainedBits (SixBranch.masks i)) : ℝ)) = -1/21 := by
    exact_mod_cast signed_sum
  have hsum : (∑ i : Fin 11, (SixBranch.entropyCoefficient i : ℝ)*
      -(coefficientQ (retainedBits (SixBranch.masks i)) : ℝ)) = 1/21 := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hs]
    ring
  rw [hsum] at hh
  exact hh


lemma blockEntropy_at_zero (P e : ℝ) (U V : ℝ → ℝ) :
    ConditionalZY.blockEntropy P e U V 0 =
      Real.negMulLog e + Real.negMulLog (P-e) := by
  unfold ConditionalZY.blockEntropy ConditionalZY.blockDet
    ConditionalZY.blockLow ConditionalZY.blockHigh
  simp only [zero_mul, add_zero, sub_zero]
  rw [show P^2-4*(e*(P-e)) = (P-2*e)^2 by ring, Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ P-2*e
  · rw [abs_of_nonneg h]
    rw [show (P-(P-2*e))/2 = e by ring,
      show (P+(P-2*e))/2 = P-e by ring]
  · rw [abs_of_neg (lt_of_not_ge h)]
    rw [show (P- -(P-2*e))/2 = P-e by ring,
      show (P+ -(P-2*e))/2 = e by ring]
    ring

lemma groupEntropy_zero (I : Finset (Fin 4)) (s : Observed I) :
    groupEntropy I s 0 = Real.negMulLog (exceptionMass I s) +
      Real.negMulLog (groupMass I s - exceptionMass I s) :=
  blockEntropy_at_zero _ _ _ _


lemma spectralZY_zero : spectralZY 0 = 0 := by
  have hh := Baseline.entropy_baseline_zero
  simpa [spectralZY, subsystemEntropy, groupEntropy_zero,
    groupMass_cast, exceptionMass_cast, Baseline.baselineSum, Rat.cast_sub] using hh

lemma subsystemEntropy_physical (i : Fin 11) (t : ℝ) (ht : 0 ≤ t) :
    subsystemEntropy i t = Real.log 2 *
      (subsetMarginal (Real.sqrt t) (retainedBits (SixBranch.masks i))).vonNeumann := by
  rw [subsetMarginal_hEntropy_blocks]
  apply Finset.sum_congr rfl
  intro s _
  exact (marginalBlock_sqrt_hEntropy t ht _ s).symm

/-- The signed block spectral function is exactly the actual quantum-conditioned
Zhang--Yeung quantity of the five-qubit state, in natural entropy units. -/
theorem quantumZYNats_eq_spectralZY (t : ℝ) (ht : 0 ≤ t) :
    quantumZYNats (Real.sqrt t) = spectralZY t := by
  unfold quantumZYNats
  rw [quantumZY_eq_entropy_functional]
  unfold spectralZY
  simp_rw [subsystemEntropy_physical _ t ht]
  norm_num [ConditionalZY.zy, entropyProfile, Fin.sum_univ_succ,
    SixBranch.entropyCoefficient, SixBranch.masks, Fin.coe_ofNat_eq_mod]
  ring_nf
  rfl

/-- The logarithmic coefficient is proved for the actual QIT density state and
its actual partial-trace von Neumann entropies, not for an assumed entropy model. -/
theorem quantumZY_logarithmic_limit :
    Tendsto (fun t => quantumZYNats (Real.sqrt t)/(t*Real.log t))
      (𝓝[>] 0) (𝓝 (1/21 : ℝ)) := by
  have hh := spectralZY_centered_limit
  rw [spectralZY_zero] at hh
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)] with t ht
  rw [quantumZYNats_eq_spectralZY t ht.le]

/-- There is a punctured interval of genuine five-qubit counterexamples. -/
theorem actual_quantum_counterexample_interval :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → quantumZY (Real.sqrt t) < 0 := by
  obtain ⟨δ,hδ,hh⟩ := negative_interval_of_positive_log_ratio
    (fun t => quantumZYNats (Real.sqrt t)) (1/21) (by norm_num)
    quantumZY_logarithmic_limit
  refine ⟨δ,hδ,?_⟩
  intro t hp ht
  have hn := hh t hp ht
  unfold quantumZYNats at hn
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  nlinarith

/-- A fully separable, positive trace-one state of five qubits violates the
quantum-conditioned Zhang--Yeung inequality. All entropies are QIT's actual
spectral von Neumann entropies of physical partial traces. -/
theorem exists_fully_separable_five_qubit_violation :
    ∃ ε > 0, IsFullySeparable5 (witness ε) ∧ quantumZY ε < 0 := by
  obtain ⟨δ,hδ,hh⟩ := actual_quantum_counterexample_interval
  refine ⟨Real.sqrt (δ/2), Real.sqrt_pos.mpr (by linarith),
    witness_fully_separable _, ?_⟩
  exact hh (δ/2) (by linarith) (by linarith)


/-- Negativity holds throughout a small positive interval in the original
amplitude parameter, as stated in the manuscript. -/
theorem actual_quantum_counterexample_epsilon_interval :
    ∃ η > 0, ∀ ε, 0 < ε → ε < η → quantumZY ε < 0 := by
  obtain ⟨δ,hδ,hh⟩ := actual_quantum_counterexample_interval
  refine ⟨min 1 δ, lt_min (by norm_num) hδ, ?_⟩
  intro ε hp he
  have h1 : ε < 1 := lt_of_lt_of_le he (min_le_left _ _)
  have hδ' : ε < δ := lt_of_lt_of_le he (min_le_right _ _)
  have hs : ε^2 < δ := by nlinarith
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos hp] using hh (ε^2) (sq_pos_of_pos hp) hs

end
end ConditionalZhangYeung.WitnessLimit
