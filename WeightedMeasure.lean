import WindowLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The power-weighted law of a positive clock

We construct the probability measure, push it forward under the logarithmic
window variable, and apply the real Laplace-transform criterion.
-/

open MeasureTheory Filter Real Set GaussianClocks.CriticalWindow
open scoped Topology ENNReal

namespace GaussianClocks.WeightedMeasure

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {W : ℝ → Ω → ℝ} {p m ρ : ℝ}

/-- Conditions at a fixed scale. -/
structure Admissible (ν : Measure Ω) (W : ℝ → Ω → ℝ) (p ρ : ℝ) : Prop where
  measurable : Measurable (W ρ)
  pos : ∀ᵐ ω ∂ν, 0 < W ρ ω
  finite : Integrable (fun ω => W ρ ω ^ p) ν

def weight (ν : Measure Ω) (W : ℝ → Ω → ℝ) (p ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (W ρ ω ^ p / moment ν W ρ p)

def law (ν : Measure Ω) (W : ℝ → Ω → ℝ) (p m ρ : ℝ) : Measure ℝ :=
  (ν.withDensity (weight ν W p ρ)).map (fun ω => window ρ m (W ρ ω))

theorem Admissible.weight_meas (h : Admissible ν W p ρ) :
    Measurable (weight ν W p ρ) :=
  ((h.measurable.pow_const p).div_const (moment ν W ρ p)).ennreal_ofReal

theorem Admissible.window_meas (h : Admissible ν W p ρ) (m : ℝ) :
    Measurable (fun ω => window ρ m (W ρ ω)) :=
  ((measurable_const.mul (h.measurable.pow_const m)).log.neg).div_const _

theorem weight_finite (ν : Measure Ω) (W : ℝ → Ω → ℝ) (p ρ : ℝ) :
    ∀ᵐ ω ∂ν, weight ν W p ρ ω < ∞ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

variable [IsProbabilityMeasure ν]

theorem Admissible.moment_pos (h : Admissible ν W p ρ) :
    0 < moment ν W ρ p := by
  have hn : 0 ≤ᵐ[ν] (fun ω => W ρ ω ^ p) :=
    h.pos.mono fun _ hw => (rpow_pos_of_pos hw p).le
  have hne : moment ν W ρ p ≠ 0 := by
    intro he
    have he' := (integral_eq_zero_iff_of_nonneg_ae hn h.finite).mp he
    obtain ⟨ω, hw, hz⟩ := (h.pos.and he').exists
    exact (rpow_pos_of_pos hw p).ne' hz
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn) hne.symm

theorem Admissible.density (h : Admissible ν W p ρ) :
    ∀ᵐ ω ∂ν, (weight ν W p ρ ω).toReal = W ρ ω ^ p / moment ν W ρ p := by
  filter_upwards [h.pos] with ω hw
  exact ENNReal.toReal_ofReal (div_nonneg (rpow_pos_of_pos hw p).le h.moment_pos.le)

theorem law_probability (h : Admissible ν W p ρ) (m : ℝ) :
    IsProbabilityMeasure (law ν W p m ρ) := by
  constructor
  have hp : 0 ≤ᵐ[ν] (fun ω => W ρ ω ^ p / moment ν W ρ p) :=
    h.pos.mono fun _ hw => div_nonneg (rpow_pos_of_pos hw p).le h.moment_pos.le
  rw [law, Measure.map_apply (h.window_meas m) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal (h.finite.div_const _) hp,
    integral_div]
  change ENNReal.ofReal (moment ν W ρ p / moment ν W ρ p) = 1
  rw [div_self h.moment_pos.ne', ENNReal.ofReal_one]

/-- Integral identity for the explicitly constructed law. -/
theorem law_integral (h : Admissible ν W p ρ) (m : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂law ν W p m ρ) =
      (∫ ω, f (window ρ m (W ρ ω)) * W ρ ω ^ p ∂ν) / moment ν W ρ p := by
  rw [law, integral_map (h.window_meas m).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h.weight_meas (weight_finite _ _ _ _),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [h.density] with ω he
  rw [he, smul_eq_mul]
  ring

theorem law_transform (h : Admissible ν W p ρ) (m δ : ℝ) :
    (∫ x, exp (-δ * x) ∂law ν W p m ρ) = weightedLT ν W p m δ ρ :=
  law_integral h m (measurable_const.mul measurable_id).exp

/-- A finite moment at the shifted order suffices for integrability. -/
theorem transform_integrable (h : Admissible ν W p ρ) (hρ : 0 < ρ) {δ : ℝ}
    (hi : Integrable (fun ω => W ρ ω ^ (p + m * shift δ ρ)) ν) :
    Integrable (fun x => exp (-δ * x)) (law ν W p m ρ) := by
  have he : Measurable (fun x : ℝ => exp (-δ * x)) := (measurable_const.mul measurable_id).exp
  unfold law
  rw [integrable_map_measure he.aestronglyMeasurable (h.window_meas m).aemeasurable,
    integrable_withDensity_iff_integrable_smul' h.weight_meas (weight_finite _ _ _ _)]
  apply ((hi.const_mul (ρ ^ shift δ ρ)).div_const (moment ν W ρ p)).congr
  filter_upwards [h.pos, h.density] with ω hw hd
  simp only [Function.comp_apply, hd, smul_eq_mul]
  rw [← tilt_identity hρ hw]
  ring

/-- Conditional weak convergence for the clock law constructed above.
The only asymptotic premises are the normalized endpoint and the moving
order expansion. No pushforward identity is taken as a hypothesis. -/
theorem weak_weighted_law {a A c : ℝ} (ha : 0 < a) (hA : 0 < A)
    {D : ℝ → ℝ} (hw : ∀ᶠ ρ in atTop, Admissible ν W p ρ)
    (hi : ∀ δ : ℝ, ∀ᶠ ρ in atTop, Integrable (fun ω => W ρ ω ^ (p + m * shift δ ρ)) ν)
    (hD : ∀ᶠ ρ in atTop, D ρ ≠ 0)
    {M g : ℝ → ℝ} (hM : Tendsto M (𝓝 0) (𝓝 1)) (hg : Tendsto g (𝓝 0) (𝓝 1))
    (h₀ : Tendsto (fun ρ => scaled ν W D p m ρ 0 - log (log ρ)) atTop (𝓝 c))
    (herr : ∀ δ : ℝ, δ ≠ 0 → Tendsto (fun ρ => scaled ν W D p m ρ (shift δ ρ) -
      g (shift δ ρ) * leading a (A * log ρ) M (shift δ ρ)) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun ρ => ∫ x, f x ∂law ν W p m ρ) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  refine WindowLaw.weighted_law (μ := law ν W p m) ν ha hA
    (hw.mono fun _ h => h.pos) hD hM hg h₀ herr ?_ ?_ hf hb
  · intro δ
    filter_upwards [hw, eventually_gt_atTop (0 : ℝ), hi δ] with ρ h hρ hi'
    exact transform_integrable h hρ hi'
  · intro δ
    exact hw.mono fun _ h => law_transform h m δ

private theorem phi_pos (δ : ℝ) : 0 < phi δ := by
  rcases lt_trichotomy δ 0 with h | rfl | h
  · rw [phi_nonzero h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (one_lt_exp_iff.mpr (neg_pos.mpr h))) h
  · rw [phi_zero]
    exact one_pos
  · rw [phi_nonzero h.ne']
    exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos h))) h

omit [IsProbabilityMeasure ν] in
private theorem finite_of_ratio {D r : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (ht : Tendsto (fun ρ => scaled ν W D p m ρ (r ρ) / log (log ρ)) atTop (𝓝 b)) :
    ∀ᶠ ρ in atTop, D ρ ≠ 0 ∧
      Integrable (fun ω => W ρ ω ^ (p + m * r ρ)) ν := by
  filter_upwards [ht.eventually (lt_mem_nhds hb)] with ρ hρ
  constructor
  · intro hD
    simp [scaled, hD] at hρ
  · by_contra he
    simp [scaled, moment, integral_undef he] at hρ

/-- A version requiring only measurable, almost surely positive input and
the two normalized expansions. Since the Bochner integral is zero outside
its integrability domain, a nonzero limiting ratio implies eventual
integrability at each order used. -/
theorem clock_limit {a A c : ℝ} (ha : 0 < a) (hA : 0 < A)
    {D : ℝ → ℝ} (hw : ∀ᶠ ρ in atTop, Measurable (W ρ) ∧ ∀ᵐ ω ∂ν, 0 < W ρ ω)
    {M g : ℝ → ℝ} (hM : Tendsto M (𝓝 0) (𝓝 1)) (hg : Tendsto g (𝓝 0) (𝓝 1))
    (h₀ : Tendsto (fun ρ => scaled ν W D p m ρ 0 - log (log ρ)) atTop (𝓝 c))
    (herr : ∀ δ : ℝ, δ ≠ 0 → Tendsto (fun ρ => scaled ν W D p m ρ (shift δ ρ) -
      g (shift δ ρ) * leading a (A * log ρ) M (shift δ ρ)) atTop (𝓝 0)) :
    (∀ᶠ ρ in atTop, IsProbabilityMeasure (law ν W p m ρ)) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      Tendsto (fun ρ => ∫ x, f x ∂law ν W p m ρ) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have hfin := finite_of_ratio (r := fun _ => 0) one_pos
    (endpoint_ratio (f := fun ρ => scaled ν W D p m ρ 0) h₀)
  have hadm : ∀ᶠ ρ in atTop, Admissible ν W p ρ := by
    filter_upwards [hw, hfin] with ρ hρ hρ'
    exact ⟨hρ.1, hρ.2, by simpa using hρ'.2⟩
  refine ⟨hadm.mono (fun _ h => law_probability h m), ?_⟩
  intro f hf B hb
  refine weak_weighted_law ha hA hadm ?_ (hfin.mono fun _ h => h.1) hM hg h₀ herr hf hb
  intro δ
  by_cases he : δ = 0
  · subst δ
    simpa only [shift, zero_div, mul_zero, add_zero] using hadm.mono (fun _ h => h.finite)
  · have ht := window_ratio ha hA he hM (f := fun ρ => scaled ν W D p m ρ (shift δ ρ))
      hg (herr δ he)
    exact (finite_of_ratio (r := shift δ) (phi_pos δ) ht).mono fun _ h => h.2

end

#print axioms Admissible.moment_pos
#print axioms law_probability
#print axioms law_integral
#print axioms law_transform
#print axioms transform_integrable
#print axioms weak_weighted_law
#print axioms clock_limit

end GaussianClocks.WeightedMeasure
