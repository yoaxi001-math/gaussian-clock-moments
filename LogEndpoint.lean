import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The logarithmic endpoint in the two-kernel expansion

The input here is a pair of positive random variables. No independence or
density is needed. Once their distribution functions occur in the split
integral in the manuscript, the endpoint calculation works under an
absolute log-moment assumption. The split itself and the specific
Gaussian-field spectral estimates are separate analytic steps.
-/

open MeasureTheory Filter Set Real
open scoped Topology

namespace GaussianClocks.LogEndpoint

noncomputable section

/-- Element of logarithmic length supported on [a,b). -/
def slice (a b : ℝ) : ℝ → ℝ := (Ico a b).indicator (fun y => y⁻¹)

theorem slice_integrable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (slice a b) := by
  rw [slice, integrable_indicator_iff measurableSet_Ico]
  have h : ContinuousOn (fun y : ℝ => y⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne'
  exact h.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem slice_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ y, slice a b y) = max (log b - log a) 0 := by
  rcases le_total a b with h | h
  · have hc : ContinuousOn (fun y : ℝ => y⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne'
    rw [slice, integral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le h, max_eq_left (sub_nonneg.mpr (log_le_log ha h))]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := log)
    · intro y hy
      rw [uIcc_of_le h] at hy
      exact hasDerivAt_log (ha.trans_le hy.1).ne'
    · exact hc.intervalIntegrable_of_Icc h
  · rw [max_eq_right (sub_nonpos.mpr (log_le_log hb h))]
    simp [slice, Ico_eq_empty_of_le h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Positive measurable input, with integrability required only for its log. -/
structure LogInput (μ : Measure Ω) where
  val : Ω → ℝ
  measurable : Measurable val
  pos : ∀ ω, 0 < val ω
  logInt : Integrable (fun ω => log (val ω)) μ

def unitInput (μ : Measure Ω) [IsProbabilityMeasure μ] : LogInput μ :=
  ⟨fun _ => 1, measurable_const, fun _ => one_pos, integrable_const _⟩

def LogInput.rescale (U : LogInput μ) (κ : ℝ) (hκ : 0 < κ) : LogInput μ where
  val ω := U.val ω / κ
  measurable := U.measurable.div_const _
  pos ω := div_pos (U.pos ω) hκ
  logInt := by
    have he : (fun ω => log (U.val ω / κ)) = fun ω => log (U.val ω) - log κ :=
      funext fun ω => log_div (U.pos ω).ne' hκ.ne'
    rw [he]
    exact U.logInt.sub (integrable_const _)

def meanSlice (U V : LogInput μ) (y : ℝ) : ℝ :=
  ∫ ω, slice (U.val ω) (V.val ω) y ∂μ

/-- The logarithmic length may be averaged before or after integrating in y.
The product integral is absolutely convergent. -/
theorem average_slice (U V : LogInput μ) :
    Integrable (meanSlice U V) ∧
    (∫ y, meanSlice U V y) = ∫ ω, max (log (V.val ω) - log (U.val ω)) 0 ∂μ := by
  let f := fun (ω : Ω) (y : ℝ) => slice (U.val ω) (V.val ω) y
  have hmeas : Measurable (Function.uncurry f) := by
    have hs : MeasurableSet {x : Ω × ℝ | U.val x.1 ≤ x.2 ∧ x.2 < V.val x.1} :=
      (measurableSet_le (U.measurable.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (V.measurable.comp measurable_fst))
    exact measurable_snd.inv.indicator hs
  have hf : Integrable (Function.uncurry f) (μ.prod volume) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun ω => slice_integrable (U.pos ω) (V.val ω)), ?_⟩
    have he : (fun ω => ∫ y, ‖f ω y‖) =
        fun ω => max (log (V.val ω) - log (U.val ω)) 0 := by
      funext ω
      have hn : ∀ y, 0 ≤ f ω y := Set.indicator_nonneg
        (fun _ hy => inv_nonneg.mpr ((U.pos ω).le.trans hy.1))
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
      exact slice_integral (U.pos ω) (V.pos ω)
    change Integrable (fun ω => ∫ y, ‖f ω y‖) μ
    rw [he]
    exact (V.logInt.sub U.logInt).pos_part
  refine ⟨hf.integral_prod_right, ?_⟩
  unfold meanSlice
  rw [← integral_integral_swap hf]
  exact integral_congr_ae (Eventually.of_forall fun ω => slice_integral (U.pos ω) (V.pos ω))

omit [IsProbabilityMeasure μ] in
theorem meanSlice_eq (U V : LogInput μ) (y : ℝ) :
    meanSlice U V y = μ.real {ω | U.val ω ≤ y ∧ y < V.val ω} * y⁻¹ := by
  let s := {ω | U.val ω ≤ y ∧ y < V.val ω}
  have hs : MeasurableSet s :=
    (measurableSet_le U.measurable measurable_const).inter
      (measurableSet_lt measurable_const V.measurable)
  have h : (fun ω => slice (U.val ω) (V.val ω) y) = s.indicator (fun _ => y⁻¹) := by
    funext ω
    simp [slice, s, indicator, mem_Ico]
  rw [meanSlice, h, integral_indicator hs, setIntegral_const, smul_eq_mul]

/-- The first integral in the split formula at r = 0. -/
def low (U : LogInput μ) (κ : ℝ) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, μ.real {ω | U.val ω ≤ κ * y} * y⁻¹

/-- The second integral in the split formula at r = 0. -/
def high (V : LogInput μ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (μ.real {ω | y < V.val ω} - if y < 1 then 1 else 0) * y⁻¹

theorem low_identity (U : LogInput μ) {κ : ℝ} (hκ : 0 < κ) :
    low U κ = ∫ ω, max (log κ - log (U.val ω)) 0 ∂μ := by
  have h : (Ioo (0 : ℝ) 1).indicator
      (fun y => μ.real {ω | U.val ω ≤ κ * y} * y⁻¹) =
      meanSlice (U.rescale κ hκ) (unitInput μ) := by
    funext y
    rw [meanSlice_eq]
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      simp [LogInput.rescale, unitInput, hy.2, div_le_iff₀ hκ, mul_comm y κ]
    · rw [indicator_of_not_mem hy]
      have he : {ω | (U.rescale κ hκ).val ω ≤ y ∧ y < (unitInput μ).val ω} = ∅ := by
        apply Set.eq_empty_of_forall_not_mem
        exact fun ω hω => hy ⟨((U.rescale κ hκ).pos ω).trans_le hω.1, hω.2⟩
      simp [he]
  rw [low, ← integral_indicator measurableSet_Ioo, h, (average_slice _ _).2]
  apply integral_congr_ae
  filter_upwards with ω
  simp [unitInput, LogInput.rescale, log_div (U.pos ω).ne' hκ.ne']

theorem high_identity (V : LogInput μ) :
    high V = ∫ ω, log (V.val ω) ∂μ := by
  let O := unitInput μ
  have h : (Ioi (0 : ℝ)).indicator
      (fun y => (μ.real {ω | y < V.val ω} - if y < 1 then 1 else 0) * y⁻¹) =
      fun y => meanSlice O V y - meanSlice V O y := by
    funext y
    rw [meanSlice_eq, meanSlice_eq]
    change _ = μ.real {ω | 1 ≤ y ∧ y < V.val ω} * y⁻¹ -
      μ.real {ω | V.val ω ≤ y ∧ y < 1} * y⁻¹
    rcases lt_or_ge y 1 with hy | hy
    · have hc : {ω | V.val ω ≤ y} = {ω | y < V.val ω}ᶜ := by
        ext; simp
      by_cases hp : 0 < y
      · rw [indicator_of_mem (mem_Ioi.mpr hp)]
        simp [hy, not_le.mpr hy, hc, measureReal_compl (measurableSet_lt measurable_const V.measurable)]
        ring
      · have he : {ω | V.val ω ≤ y} = ∅ := by
          apply Set.eq_empty_of_forall_not_mem
          exact fun ω hω => hp ((V.pos ω).trans_le hω)
        simp [indicator_of_not_mem (show y ∉ Ioi (0 : ℝ) by exact hp), he, hy, not_le.mpr hy]
    · rw [indicator_of_mem (mem_Ioi.mpr (one_pos.trans_le hy))]
      simp [hy, not_lt.mpr hy]
  have h₁ : Integrable (fun ω => max (log (V.val ω) - log (O.val ω)) 0) μ :=
    (V.logInt.sub O.logInt).pos_part
  have h₂ : Integrable (fun ω => max (log (O.val ω) - log (V.val ω)) 0) μ :=
    (O.logInt.sub V.logInt).pos_part
  rw [high, ← integral_indicator measurableSet_Ioi, h,
    integral_sub (average_slice O V).1 (average_slice V O).1, (average_slice O V).2,
    (average_slice V O).2, ← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with ω
  simp [O, unitInput]

/-- Truncated logarithmic lengths capture the constant without a
separate estimate on the high tail of U. -/
theorem low_limit (U : LogInput μ) :
    Tendsto (fun κ => low U κ - log κ) atTop (𝓝 (-(∫ ω, log (U.val ω) ∂μ))) := by
  let f := fun (κ : ℝ) (ω : Ω) => max (log κ - log (U.val ω)) 0 - log κ
  have hint (κ : ℝ) : Integrable (fun ω => max (log κ - log (U.val ω)) 0) μ :=
    ((integrable_const (log κ)).sub U.logInt).pos_part
  have ht : Tendsto (fun κ => ∫ ω, f κ ω ∂μ) atTop (𝓝 (∫ ω, -log (U.val ω) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => |log (U.val ω)|)
    · exact Eventually.of_forall fun κ =>
        ((hint κ).sub (integrable_const (log κ))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      have hk := log_nonneg hκ
      unfold f
      rcases le_total (log (U.val ω)) (log κ) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), sub_right_comm, sub_self, zero_sub, abs_neg]
      · rw [max_eq_right (sub_nonpos.mpr h), zero_sub, abs_neg, abs_of_nonneg hk,
          abs_of_nonneg (hk.trans h)]
        exact h
    · exact U.logInt.abs
    · filter_upwards with ω
      apply tendsto_const_nhds.congr'
      filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (log (U.val ω)))]
        with κ hκ
      unfold f
      rw [max_eq_left (sub_nonneg.mpr hκ)]
      ring
  rw [integral_neg] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  unfold f
  rw [low_identity U hκ, integral_sub (hint κ) (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul]

variable {Ψ : Type*} [MeasurableSpace Ψ] {ν : Measure Ψ} [IsProbabilityMeasure ν]

/-- Subtract the log log term from the split expression. The limit
includes the logarithmic correction from each of the two scales. -/
theorem double_log (U : LogInput μ) (V : LogInput ν) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ρ => low U (A * log ρ) + high V - log (log ρ)) atTop
      (𝓝 (log A - (∫ ω, log (U.val ω) ∂μ) + ∫ ω, log (V.val ω) ∂ν)) := by
  have ht := (low_limit U).comp (Real.tendsto_log_atTop.const_mul_atTop hA)
  rw [sub_eq_add_neg, ← high_identity V]
  apply ((tendsto_const_nhds.add ht).add_const (high V)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  simp only [Function.comp_apply, log_mul hA.ne' (log_pos hρ).ne']
  ring

/-- Conditional transfer to either normalized clock. The error premise
is precisely the split at r = 0, with no assumed log log asymptotic. -/
theorem double_log_of_split (U : LogInput μ) (V : LogInput ν)
    {A : ℝ} (hA : 0 < A) {M : ℝ → ℝ}
    (h : Tendsto (fun ρ => M ρ - (low U (A * log ρ) + high V)) atTop (𝓝 0)) :
    Tendsto (fun ρ => M ρ - log (log ρ)) atTop
      (𝓝 (log A - (∫ ω, log (U.val ω) ∂μ) + ∫ ω, log (V.val ω) ∂ν)) := by
  have ht := h.add (double_log U V hA)
  rw [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun ρ => by ring

end

#print axioms average_slice
#print axioms low_identity
#print axioms high_identity
#print axioms low_limit
#print axioms double_log
#print axioms double_log_of_split

end GaussianClocks.LogEndpoint
