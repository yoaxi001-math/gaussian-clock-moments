import FirstPassage

/-!
The capped first arrival realized by a random level U / s of the
integrated rate.  Independence is encoded by the product measure.
No process of subsequent arrivals is constructed.
-/

open MeasureTheory Set Filter
open GaussianClocks.ClockIntegrals GaussianClocks.FirstPassage

namespace GaussianClocks.ExponentialClock

noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ]
variable {α s T : ℝ} {R : Rate μ α} {U : Ξ → ℝ}

structure UnitExp (ν : Measure Ξ) (U : Ξ → ℝ) : Prop where
  measurable : Measurable U
  survival : ∀ u : ℝ, 0 ≤ u → ν.real {ξ | u < U ξ} = Real.exp (-u)

def arrival (R : Rate μ α) (U : Ξ → ℝ) (T s : ℝ) (z : Ω × Ξ) : ℝ :=
  clock R T (U z.2 / s) z.1

/-- The exceptional set of paths is independent of the level. -/
theorem all_levels (hr : Regular R) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂μ, ∀ x : ℝ, clock R T x ω ∈ Icc 0 T ∧
      ∀ t ∈ Ico 0 T, (t < clock R T x ω ↔ window R (t, ω) < x) := by
  filter_upwards [hr.paths, window_strict hr] with ω hc hm x
  exact first_spec hT x (intervalIntegral.continuousOn_primitive hc.integrableOn_Icc)
    (hm.monotoneOn.mono Icc_subset_Ici_self)

theorem survival_at_level (hu : UnitExp ν U) (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    ν.real {ξ | x < U ξ / s} = Real.exp (-s * x) := by
  have eq : {ξ | x < U ξ / s} = {ξ | s * x < U ξ} := by
    ext ξ
    simp [lt_div_iff₀ hs, mul_comm]
  rw [eq, hu.survival _ (mul_nonneg hs.le hx), neg_mul]

/-- Conditional on the intensity path, the probability of no arrival by
t is the exponential of minus the cumulative rate, simultaneously for
every t below the cap. -/
theorem path_survival (hr : Regular R) (hu : UnitExp ν U) (hs : 0 < s) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Ico 0 T,
      ν.real {ξ | t < arrival R U T s (ω, ξ)} = Real.exp (-s * window R (t, ω)) := by
  filter_upwards [all_levels hr hT] with ω hω t ht
  have he : {ξ | t < arrival R U T s (ω, ξ)} = {ξ | window R (t, ω) < U ξ / s} := by
    ext ξ
    exact (hω _).2 t ht
  rw [he]
  exact survival_at_level hu hs (window_nonneg _ _)

variable [IsProbabilityMeasure ν]

theorem product_indicator (R : Rate μ α) (hu : UnitExp ν U) (hs : 0 < s)
    (t : ℝ) :
    (∫ z, if window R (t, z.1) < U z.2 / s then (1 : ℝ) else 0 ∂μ.prod ν) =
      flux μ (fun ω => window R (t, ω)) s := by
  let f := fun z : Ω × Ξ => if window R (t, z.1) < U z.2 / s then (1 : ℝ) else 0
  have hI : Integrable f (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt
        ((window_measurable R).comp (measurable_const.prodMk measurable_fst))
        ((hu.measurable.comp measurable_snd).div_const s)) measurable_const
          measurable_const).aestronglyMeasurable
    · exact ae_of_all _ fun z => by unfold f; split <;> simp
  rw [integral_prod _ hI]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => (indicator_integral measurable_const
    (hu.measurable.div_const s)).trans (survival_at_level hu hs (window_nonneg R (t, ω)))

/-- Unconditional survival, with all paths integrated out. -/
theorem survival (hr : Regular R) (hu : UnitExp ν U) (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (μ.prod ν).real {z | t < arrival R U T s z} =
      flux μ (fun ω => window R (t, ω)) s := by
  have hm : Measurable (fun z : Ω × Ξ => window R (t, z.1)) :=
    (window_measurable R).comp (measurable_const.prodMk measurable_fst)
  have hn : Measurable (fun z : Ω × Ξ => U z.2 / s) :=
    (hu.measurable.comp measurable_snd).div_const s
  rw [← product_indicator R hu hs t, indicator_integral hm hn]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (all_levels hr (le_trans ht.1 ht.2.le))] with z hz
  exact propext ((hz _).2 t ht)

/-- The normalized p-th moment of the actual random-level first passage.
The sampling time has the indicated distribution on the capped window. -/
theorem arrival_moment (hr : Regular R) (hu : UnitExp ν U) (hs : 0 < s)
    (hT : 0 < T) (p : ℝ) {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hk : ∀ᵐ t ∂κ, t ∈ Ico 0 T)
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p) :
    Integrable (fun z => arrival R U T s z ^ p) (μ.prod ν) ∧
    flux (κ.prod μ) (window R) s =
      (∫ z, arrival R U T s z ^ p ∂μ.prod ν) / T ^ p := by
  let f := fun w : ℝ × Ω × Ξ =>
    if window R (w.1, w.2.1) < U w.2.2 / s then (1 : ℝ) else 0
  have hI : Integrable f (κ.prod (μ.prod ν)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt
        ((window_measurable R).comp (measurable_fst.prodMk measurable_snd.fst))
        ((hu.measurable.comp measurable_snd.snd).div_const s)) measurable_const
          measurable_const).aestronglyMeasurable
    · exact ae_of_all _ fun z => by unfold f; split <;> simp
  have he : (fun z => ∫ t, f (t, z) ∂κ) =ᵐ[μ.prod ν]
      (fun z => arrival R U T s z ^ p / T ^ p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (all_levels hr hT.le)] with z hz
    have h := hz (U z.2 / s)
    calc
      _ = ∫ t, if t < arrival R U T s z then (1 : ℝ) else 0 ∂κ := by
        apply integral_congr_ae
        filter_upwards [hk] with t ht
        simp only [f, arrival, h.2 t ht]
      _ = _ := (indicator_integral measurable_id measurable_const).trans (law _ h.1)
  have hpow : T ^ p ≠ 0 := (Real.rpow_pos_of_pos hT p).ne'
  constructor
  · refine ((hI.integral_prod_right.congr he).mul_const (T ^ p)).congr ?_
    exact ae_of_all _ fun _ => div_mul_cancel₀ _ hpow
  · rw [flux_as_time_average R κ hs, ← integral_div]
    calc
      _ = ∫ t, ∫ z, f (t, z) ∂μ.prod ν ∂κ :=
        integral_congr_ae (ae_of_all _ fun t => (product_indicator R hu hs t).symm)
      _ = ∫ w, f w ∂κ.prod (μ.prod ν) := (integral_prod _ hI).symm
      _ = _ := (integral_prod_symm _ hI).trans (integral_congr_ae he)

/-- Any capped waiting time with the Cox no-event probabilities below
the cap has the same p-th moment as the random-level first passage. -/
theorem same_moment_of_survival {Λ : Type*} [MeasurableSpace Λ]
    {ρ : Measure Λ} [IsProbabilityMeasure ρ] {W : Λ → ℝ}
    (hr : Regular R) (hu : UnitExp ν U) (hs : 0 < s)
    (hT : 0 < T) {p : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hk : ∀ᵐ t ∂κ, t ∈ Ico 0 T)
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p)
    (hw : Measurable W) (hb : ∀ᵐ w ∂ρ, W w ∈ Icc 0 T)
    (void : ∀ t ∈ Ico 0 T, ρ.real {w | t < W w} =
      ∫ ω, Real.exp (-s * window R (t, ω)) ∂μ) :
    (∫ w, W w ^ p ∂ρ) = (∫ z, arrival R U T s z ^ p ∂μ.prod ν) := by
  have h := (flux_moment R law hk hs hw hb void).symm.trans
    (arrival_moment hr hu hs hT p hk law).2
  have hp := (Real.rpow_pos_of_pos hT p).ne'
  exact (div_left_inj' hp).mp h

/-- Transfer from a clock with the stated no-event probabilities to
an average of threshold moments. -/
theorem cox_threshold_average {Λ : Type*} [MeasurableSpace Λ]
    {ρ : Measure Λ} [IsProbabilityMeasure ρ] {W : Λ → ℝ}
    (hr : Regular R) (hu : UnitExp ν U) (hs : 0 < s)
    (hT : 0 < T) {p : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hk : ∀ᵐ t ∂κ, t ∈ Ico 0 T)
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p)
    (hw : Measurable W) (hb : ∀ᵐ w ∂ρ, W w ∈ Icc 0 T)
    (void : ∀ t ∈ Ico 0 T, ρ.real {w | t < W w} =
      ∫ ω, Real.exp (-s * window R (t, ω)) ∂μ) :
    (∫ w, W w ^ p ∂ρ) = ∫ ξ, (∫ ω, clock R T (U ξ / s) ω ^ p ∂μ) ∂ν := by
  rw [same_moment_of_survival hr hu hs hT hk law hw hb void]
  exact integral_prod_symm _ (arrival_moment hr hu hs hT p hk law).1

#print axioms path_survival
#print axioms survival
#print axioms arrival_moment
#print axioms same_moment_of_survival
#print axioms cox_threshold_average

end

end GaussianClocks.ExponentialClock
