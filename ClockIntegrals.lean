import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SignTransfer

/-!
Finite-window inputs to Theorem 7. The threshold is the *strict*
distribution function, so its complementary tail includes equality.
All distribution functions and Laplace transforms here are normalized.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace GaussianClocks.ClockIntegrals

noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} {X : Ω → ℝ} {Y : Ξ → ℝ}

def threshold (μ : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  μ.real {ω | X ω < x}

def tail (μ : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  μ.real {ω | x ≤ X ω}

def flux (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-s * X ω) ∂μ

theorem threshold_compl [IsProbabilityMeasure μ] (hm : Measurable X) (x : ℝ) :
    threshold μ X x = 1 - tail μ X x := by
  have hc : {ω | X ω < x} = {ω | x ≤ X ω}ᶜ := by ext; simp
  unfold threshold tail
  rw [hc, measureReal_compl (measurableSet_le measurable_const hm)]
  simp

/-- Layer cake gives integrability, even if the mean is zero. -/
theorem tail_integrable (hi : Integrable X μ) (hn : 0 ≤ᵐ[μ] X) :
    IntegrableOn (tail μ X) (Ioi 0) := by
  have ha : Antitone (fun t : ℝ => μ {ω | t ≤ X ω}) := by
    intro a b hab
    exact measure_mono (fun _ h => hab.trans h)
  apply integrable_toReal_of_lintegral_ne_top ha.measurable.aemeasurable
  rw [← lintegral_eq_lintegral_meas_le μ hn hi.aemeasurable]
  exact hi.lintegral_lt_top.ne

/-- The signed area uses the opposite order of the two expectations. -/
theorem threshold_area [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Measurable X) (hi : Integrable X μ) (hn : 0 ≤ᵐ[μ] X)
    (km : Measurable Y) (ki : Integrable Y ν) (kn : 0 ≤ᵐ[ν] Y) :
    IntegrableOn (fun x => threshold μ X x - threshold ν Y x) (Ioi 0) ∧
    (∫ x in Ioi 0, threshold μ X x - threshold ν Y x) =
      (∫ ω, Y ω ∂ν) - ∫ ω, X ω ∂μ := by
  have he : (fun x => threshold μ X x - threshold ν Y x) =
      (fun x => tail ν Y x - tail μ X x) := by
    funext x
    rw [threshold_compl hm, threshold_compl km]
    ring
  rw [he]
  have hX := tail_integrable hi hn
  have hY := tail_integrable ki kn
  refine ⟨hY.sub hX, ?_⟩
  rw [integral_sub hY hX, hi.integral_eq_integral_meas_le hn,
    ki.integral_eq_integral_meas_le kn]
  rfl

theorem zero_area [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Measurable X) (hi : Integrable X μ) (hn : 0 ≤ᵐ[μ] X)
    (km : Measurable Y) (ki : Integrable Y ν) (kn : 0 ≤ᵐ[ν] Y)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ω, Y ω ∂ν) :
    IntegrableOn (fun x => threshold μ X x - threshold ν Y x) (Ioi 0) ∧
    (∫ x in Ioi 0, threshold μ X x - threshold ν Y x) = 0 := by
  obtain ⟨i, e⟩ := threshold_area hm hi hn km ki kn
  exact ⟨i, e.trans (sub_eq_zero.mpr hmean.symm)⟩

theorem indicator_integral {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫ ω, if f ω < g ω then (1 : ℝ) else 0 ∂μ) = μ.real {ω | f ω < g ω} := by
  rw [← integral_indicator_one (measurableSet_lt hf hg)]
  apply integral_congr_ae
  exact ae_of_all _ (fun ω => by
    by_cases h : f ω < g ω <;> simp [indicator, h])

theorem threshold_continuous [IsFiniteMeasure μ] (hm : Measurable X)
    (hatom : ∀ x : ℝ, 0 < x → ∀ᵐ ω ∂μ, X ω ≠ x) :
    ContinuousOn (threshold μ X) (Ioi 0) := by
  have hform : threshold μ X =
      fun x => ∫ ω, if X ω < x then (1 : ℝ) else 0 ∂μ := by
    funext x
    exact (indicator_integral hm measurable_const).symm
  rw [hform]
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_integral_filter_of_norm_le_const
    (F := fun t ω => if X ω < t then (1 : ℝ) else 0)
  · exact Eventually.of_forall fun _ =>
      (Measurable.ite (measurableSet_lt hm measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
  · exact ⟨1, Eventually.of_forall fun _ => ae_of_all _ fun _ => by split <;> simp⟩
  · filter_upwards [hatom x hx] with ω hω
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hω with h | h
    · filter_upwards [Ioi_mem_nhds h] with t ht
      have hu : X ω < t := ht
      simp [h, hu]
    · filter_upwards [Iio_mem_nhds h] with t ht
      have hu : t < X ω := ht
      simp [not_lt.mpr h.le, not_lt.mpr hu.le]

theorem flux_continuous [IsFiniteMeasure μ] (hm : Measurable X) (hn : 0 ≤ᵐ[μ] X) :
    ContinuousOn (flux μ X) (Ioi 0) := by
  intro s _
  unfold ContinuousWithinAt flux
  apply tendsto_integral_filter_of_norm_le_const
    (F := fun t ω => Real.exp (-t * X ω))
  · exact Eventually.of_forall fun _ =>
      (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable
  · refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hn] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt ht)) hω)
  · exact ae_of_all _ fun ω =>
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousWithinAt

/-- Average over an independent unit exponential threshold. Its law
is specified by the survival function, with no density assumption. -/
theorem flux_as_average [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Measurable X) (hn : 0 ≤ᵐ[μ] X) (hu : Measurable Y)
    (law : ∀ u : ℝ, 0 ≤ u → ν.real {ξ | u < Y ξ} = Real.exp (-u))
    {s : ℝ} (hs : 0 < s) :
    flux μ X s = ∫ ξ, threshold μ X (Y ξ / s) ∂ν := by
  let f := fun (ω : Ω) (ξ : Ξ) => if X ω < Y ξ / s then (1 : ℝ) else 0
  have hprod : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt (hm.comp measurable_fst)
        ((hu.comp measurable_snd).div_const s)) measurable_const
          measurable_const).aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        simp only [Function.uncurry, f]
        split <;> simp
  calc
    flux μ X s = ∫ ω, ∫ ξ, f ω ξ ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hn] with ω hω
      unfold f
      rw [indicator_integral measurable_const (hu.div_const s)]
      have eq : {ξ | X ω < Y ξ / s} = {ξ | s * X ω < Y ξ} := by
        ext ξ
        simp [lt_div_iff₀ hs, mul_comm]
      rw [eq, law _ (mul_nonneg hs.le hω), neg_mul]
    _ = ∫ ξ, ∫ ω, f ω ξ ∂μ ∂ν := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => indicator_integral hm measurable_const

/-- Positive-section Fubini, with joint integrability proved from the
integrable function of section means. -/
theorem product_mean [SFinite μ] {κ : Measure ℝ} [SFinite κ]
    {A : ℝ × Ω → ℝ} (hm : Measurable A) (hn : ∀ z, 0 ≤ A z)
    (hi : ∀ᵐ t ∂κ, Integrable (fun ω => A (t, ω)) μ)
    {K : ℝ → ℝ} (hk : Integrable K κ)
    (he : ∀ᵐ t ∂κ, (∫ ω, A (t, ω) ∂μ) = K t) :
    Integrable A (κ.prod μ) ∧ (∫ z, A z ∂κ.prod μ) = ∫ t, K t ∂κ := by
  have hI : Integrable A (κ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hi, hk.congr ?_⟩
    filter_upwards [he] with t ht
    rw [← ht]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)])
  exact ⟨hI, (integral_prod A hI).trans (integral_congr_ae he)⟩

/-- The instantaneous rate.  Only marginal means and measurability
are used for the first-moment identity. -/
structure Rate (μ : Measure Ω) (α : ℝ) where
  A : ℝ × Ω → ℝ
  measurable : Measurable A
  nonneg : ∀ z, 0 ≤ A z
  integrable : ∀ t, Integrable (fun ω => A (t, ω)) μ
  mean : ∀ t, (∫ ω, A (t, ω) ∂μ) = α

variable {α : ℝ}

/-- I_t on the product of an independent sampling-time law and path law. -/
def window (R : Rate μ α) (z : ℝ × Ω) : ℝ :=
  ∫ u in Ioc 0 z.1, R.A (u, z.2)

theorem window_nonneg (R : Rate μ α) (z : ℝ × Ω) : 0 ≤ window R z :=
  integral_nonneg (fun _ => R.nonneg _)

theorem window_measurable (R : Rate μ α) : Measurable (window R) := by
  let S := {w : (ℝ × Ω) × ℝ | 0 < w.2 ∧ w.2 ≤ w.1.1}
  let B := fun w : (ℝ × Ω) × ℝ => R.A (w.2, w.1.2)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hB : Measurable B :=
    R.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  have hEq : window R = fun z => ∫ u : ℝ, S.indicator B (z, u) := by
    funext z
    rw [window, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by simp [S, B, indicator]
  rw [hEq]
  exact (hB.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

theorem window_fiber [IsProbabilityMeasure μ] (R : Rate μ α) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => window R (t, ω)) μ ∧
    (∫ ω, window R (t, ω) ∂μ) = α * t := by
  obtain ⟨hi, he⟩ := product_mean (μ := μ) (κ := volume.restrict (Ioc 0 t))
    R.measurable R.nonneg (ae_of_all _ R.integrable)
    (integrable_const α) (ae_of_all _ R.mean)
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [integral_prod_symm _ hi, setIntegral_const, Real.volume_real_Ioc_of_le ht,
    sub_zero, smul_eq_mul, mul_comm] at he
  exact he

/-- In particular, the mixed mean is independent of temporal correlation. -/
theorem window_mean [IsProbabilityMeasure μ] (R : Rate μ α)
    {κ : Measure ℝ} [SFinite κ] (hs : ∀ᵐ t ∂κ, 0 ≤ t) (hi : Integrable (fun t => t) κ) :
    Integrable (window R) (κ.prod μ) ∧
    (∫ z, window R z ∂κ.prod μ) = α * ∫ t, t ∂κ := by
  rw [← integral_const_mul]
  refine product_mean (window_measurable R) (window_nonneg R) ?_ (hi.const_mul α) ?_
  · filter_upwards [hs] with t ht
    exact (window_fiber R ht).1
  · filter_upwards [hs] with t ht
    exact (window_fiber R ht).2

theorem window_zero_area [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G : Rate μ α) (H : Rate ν α)
    {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hs : ∀ᵐ t ∂κ, 0 ≤ t) (hi : Integrable (fun t => t) κ) :
    let M := fun x =>
      threshold (κ.prod μ) (window G) x - threshold (κ.prod ν) (window H) x
    IntegrableOn M (Ioi 0) ∧ (∫ x in Ioi 0, M x) = 0 := by
  obtain ⟨iG, eG⟩ := window_mean G hs hi
  obtain ⟨iH, eH⟩ := window_mean H hs hi
  exact zero_area (window_measurable G) iG (ae_of_all _ (window_nonneg G))
    (window_measurable H) iH (ae_of_all _ (window_nonneg H)) (eG.trans eH.symm)

/-- Positivity at each fixed time almost surely is weaker than requiring
every trajectory to be positive everywhere. -/
structure Regular (R : Rate μ α) : Prop where
  paths : ∀ᵐ ω ∂μ, Continuous (fun t => R.A (t, ω))
  positive : ∀ t : ℝ, ∀ᵐ ω ∂μ, 0 < R.A (t, ω)

theorem window_strict [IsProbabilityMeasure μ] {R : Rate μ α} (hr : Regular R) :
    ∀ᵐ ω ∂μ, StrictMonoOn (fun t => window R (t, ω)) (Ici 0) := by
  have hp : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume, 0 < R.A (t, ω) :=
    (Measure.ae_ae_comm (p := fun t ω => 0 < R.A (t, ω))
      (measurableSet_lt measurable_const R.measurable)).mp (ae_of_all _ hr.positive)
  filter_upwards [hr.paths, hp] with ω hc hpos
  intro a ha b hb hab
  let f := fun t => R.A (t, ω)
  have hgt : 0 < ∫ u in a..b, f u := by
    have hnn : 0 ≤ᵐ[volume] f := ae_of_all _ fun _ => R.nonneg _
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnn
      (hc.intervalIntegrable a b)]
    refine ⟨hab, ?_⟩
    have eq : (Function.support f ∩ Ioc a b : Set ℝ) =ᵐ[volume] (Ioc a b : Set ℝ) := by
      filter_upwards [hpos] with u hu
      apply propext
      change u ∈ Function.support f ∩ Ioc a b ↔ u ∈ Ioc a b
      simp [f, Function.mem_support, hu.ne']
    rw [measure_congr eq, Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  change (∫ u in Ioc 0 a, f u) < ∫ u in Ioc 0 b, f u
  rw [← intervalIntegral.integral_of_le (show 0 ≤ a from ha),
    ← intervalIntegral.integral_of_le (show 0 ≤ b from hb),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a b)]
  exact lt_add_of_pos_right _ hgt

/-- Strictly increasing paths hit each level at most once. A time sampled
independently from a law without atoms therefore gives an atomless value. -/
theorem window_atomless [IsProbabilityMeasure μ] {R : Rate μ α} (hr : Regular R)
    {κ : Measure ℝ} [IsProbabilityMeasure κ] [NoAtoms κ]
    (hs : ∀ᵐ t ∂κ, 0 ≤ t) (x : ℝ) :
    ∀ᵐ z ∂κ.prod μ, window R z ≠ x := by
  have hm : MeasurableSet {z | window R z ≠ x} :=
    (measurableSet_eq_fun (window_measurable R) measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  apply (Measure.ae_ae_comm (p := fun t ω => window R (t, ω) ≠ x) hm).mpr
  filter_upwards [window_strict hr] with ω hω
  let S := {t : ℝ | 0 ≤ t ∧ window R (t, ω) = x}
  have hS : S.Subsingleton :=
    fun _ ha _ hb => hω.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  have havoid : ∀ᵐ t ∂κ, t ∉ S := by
    rw [ae_iff]
    simpa using hS.measure_zero κ
  filter_upwards [hs, havoid] with t ht ha
  exact fun he => ha ⟨ht, he⟩

theorem window_threshold_continuous [IsProbabilityMeasure μ] {R : Rate μ α}
    (hr : Regular R) {κ : Measure ℝ} [IsProbabilityMeasure κ] [NoAtoms κ]
    (hs : ∀ᵐ t ∂κ, 0 ≤ t) :
    ContinuousOn (threshold (κ.prod μ) (window R)) (Ioi 0) :=
  threshold_continuous (window_measurable R) (fun x _ => window_atomless hr hs x)

/-- Conditions on the component fields actually used here. Independence
and joint Gaussianity are unnecessary for this part of the argument. -/
structure UnitFields (μ : Measure Ω) (d : Nat) where
  Z : Fin d → ℝ × Ω → ℝ
  measurable : ∀ i, Measurable (Z i)
  second : ∀ i t, (∫ ω, Z i (t, ω) ^ 2 ∂μ) = 1
  paths : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => Z i (t, ω))
  nonzero : ∃ i, ∀ t : ℝ, ∀ᵐ ω ∂μ, Z i (t, ω) ≠ 0

variable {d : Nat}

theorem UnitFields.square_integrable (B : UnitFields μ d) (i : Fin d) (t : ℝ) :
    Integrable (fun ω => B.Z i (t, ω) ^ 2) μ := by
  by_contra h
  exact one_ne_zero ((B.second i t).symm.trans (integral_undef h))

def UnitFields.rate (B : UnitFields μ d) : Rate μ ((d : ℝ) / 2) where
  A z := (1 / 2 : ℝ) * ∑ i, B.Z i z ^ 2
  measurable := measurable_const.mul (Finset.measurable_sum _
    (fun i _ => (B.measurable i).pow_const 2))
  nonneg z := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  integrable t := (integrable_finset_sum _
    (fun i _ => B.square_integrable i t)).const_mul _
  mean t := by
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => B.square_integrable i t)]
    simp [B.second]
    ring

theorem UnitFields.regular (B : UnitFields μ d) : Regular B.rate where
  paths := by
    have h : ∀ᵐ ω ∂μ, ∀ i, Continuous (fun t => B.Z i (t, ω)) :=
      eventually_all.mpr B.paths
    filter_upwards [h] with ω hω
    exact continuous_const.mul (continuous_finset_sum _ (fun i _ => (hω i).pow 2))
  positive t := by
    obtain ⟨i, hi⟩ := B.nonzero
    filter_upwards [hi t] with ω hω
    exact mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hω⟩)

def deltaM (κ : Measure ℝ) (G : Rate μ α) (H : Rate ν α) (x : ℝ) : ℝ :=
  threshold (κ.prod μ) (window G) x - threshold (κ.prod ν) (window H) x

def deltaF (κ : Measure ℝ) (G : Rate μ α) (H : Rate ν α) (s : ℝ) : ℝ :=
  flux (κ.prod μ) (window G) s - flux (κ.prod ν) (window H) s

/-- The strict distribution function of the independent mixture agrees
with the time average of the section distribution functions. -/
theorem threshold_as_time_average [IsProbabilityMeasure μ] (R : Rate μ α)
    (κ : Measure ℝ) [IsProbabilityMeasure κ] (x : ℝ) :
    threshold (κ.prod μ) (window R) x =
      ∫ t, threshold μ (fun ω => window R (t, ω)) x ∂κ := by
  have hm := window_measurable R
  have hI : Integrable (fun z => if window R z < x then (1 : ℝ) else 0) (κ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt hm measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · exact ae_of_all _ fun _ => by split <;> simp
  unfold threshold
  rw [← indicator_integral hm measurable_const, integral_prod _ hI]
  apply integral_congr_ae
  exact ae_of_all _ fun t =>
    indicator_integral (hm.comp (measurable_const.prodMk measurable_id)) measurable_const

/-- The analogous formula for the flux transform. -/
theorem flux_as_time_average [IsProbabilityMeasure μ] (R : Rate μ α)
    (κ : Measure ℝ) [IsProbabilityMeasure κ] {s : ℝ} (hs : 0 < s) :
    flux (κ.prod μ) (window R) s =
      ∫ t, flux μ (fun ω => window R (t, ω)) s ∂κ := by
  apply integral_prod
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul (window_measurable R))).aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (window_nonneg R z))

open GaussianClocks.SignTransfer

/-- Endpoint signs remain analytic inputs. No assumption about the mixed
mean, continuity of the transforms, or the sign at an intermediate
threshold is used. The bounded time distribution is common to both fields. -/
theorem field_crossings [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : UnitFields μ d) (C : UnitFields ν d)
    {κ : Measure ℝ} [IsProbabilityMeasure κ] [NoAtoms κ]
    {T : ℝ} (hs : ∀ᵐ t ∂κ, t ∈ Icc 0 T)
    (hleft : positiveNearZero (deltaM κ B.rate C.rate))
    (hright : positiveAtInfinity (deltaM κ B.rate C.rate))
    (hneg : ∃ s : ℝ, 0 < s ∧ deltaF κ B.rate C.rate s < 0)
    (hlarge : positiveAtInfinity (deltaF κ B.rate C.rate)) :
    twoRoots (deltaM κ B.rate C.rate) ∧
    ∃ r : ℝ, 0 < r ∧ deltaF κ B.rate C.rate r = 0 := by
  have hnn : ∀ᵐ t ∂κ, 0 ≤ t := hs.mono (fun _ ht => ht.1)
  have hi : Integrable (fun t => t) κ := by
    refine (integrable_const T).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hs] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨i, e⟩ := window_zero_area B.rate C.rate hnn hi
  have hm : ContinuousOn (deltaM κ B.rate C.rate) (Ioi 0) :=
    (window_threshold_continuous B.regular hnn).sub (window_threshold_continuous C.regular hnn)
  have hf : ContinuousOn (deltaF κ B.rate C.rate) (Ioi 0) :=
    (flux_continuous (window_measurable B.rate) (ae_of_all _ (window_nonneg B.rate))).sub
    (flux_continuous (window_measurable C.rate) (ae_of_all _ (window_nonneg C.rate)))
  obtain ⟨s, hsp, hsn⟩ := hneg
  obtain ⟨r, hr, hfr⟩ := flux_root hf hsp hsn hlarge
  exact ⟨threshold_roots hm hleft hright (negative_of_zero_area hleft i e),
    r, hsp.trans hr, hfr⟩

/-- If the independent time has the power-law distribution on the
observation window, integrating a survival probability against this
time law yields the normalized moment of the capped random clock.
The argument allows a mass at T in the clock law. -/
theorem sampled_survival [IsProbabilityMeasure ν]
    {κ : Measure ℝ} [IsProbabilityMeasure κ] {T p : ℝ}
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p)
    (hm : Measurable Y) (hc : ∀ᵐ ξ ∂ν, Y ξ ∈ Icc 0 T) :
    (∫ t, ν.real {ξ | t < Y ξ} ∂κ) = (∫ ξ, Y ξ ^ p ∂ν) / T ^ p := by
  let f := fun (t : ℝ) (ξ : Ξ) => if t < Y ξ then (1 : ℝ) else 0
  have hprod : Integrable (Function.uncurry f) (κ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt measurable_fst (hm.comp measurable_snd))
        measurable_const measurable_const).aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        simp only [Function.uncurry, f]
        split <;> simp
  calc
    _ = ∫ t, ∫ ξ, f t ξ ∂ν ∂κ :=
      integral_congr_ae (ae_of_all _ fun _ => (indicator_integral measurable_const hm).symm)
    _ = ∫ ξ, ∫ t, f t ξ ∂κ ∂ν := integral_integral_swap hprod
    _ = _ := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [hc] with ξ hξ
      exact (indicator_integral measurable_id measurable_const).trans (law _ hξ)

/-- A first-passage time is supplied by its usual event description
below the cap, with no event identity required at T. -/
theorem threshold_moment [IsProbabilityMeasure μ] (R : Rate μ α)
    {κ : Measure ℝ} [IsProbabilityMeasure κ] {T p x : ℝ}
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p)
    (hs : ∀ᵐ t ∂κ, t ∈ Ico 0 T)
    (hm : Measurable X) (hc : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 T)
    (hit : ∀ t ∈ Ico 0 T, ∀ᵐ ω ∂μ, t < X ω ↔ window R (t, ω) < x) :
    threshold (κ.prod μ) (window R) x = (∫ ω, X ω ^ p ∂μ) / T ^ p := by
  rw [threshold_as_time_average, ← sampled_survival law hm hc]
  apply integral_congr_ae
  filter_upwards [hs] with t ht
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hit t ht] with ω hω
  exact propext hω.symm

/-- For arrivals the input is the survival law averaged over paths.
The arrival clock may be defined on a different probability space. -/
theorem flux_moment [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R : Rate μ α)
    {κ : Measure ℝ} [IsProbabilityMeasure κ] {T p s : ℝ}
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p)
    (hs : ∀ᵐ t ∂κ, t ∈ Ico 0 T) (hpos : 0 < s)
    (hm : Measurable Y) (hc : ∀ᵐ ξ ∂ν, Y ξ ∈ Icc 0 T)
    (void : ∀ t ∈ Ico 0 T, ν.real {ξ | t < Y ξ} =
      ∫ ω, Real.exp (-s * window R (t, ω)) ∂μ) :
    flux (κ.prod μ) (window R) s = (∫ ξ, Y ξ ^ p ∂ν) / T ^ p := by
  rw [flux_as_time_average R κ hpos, ← sampled_survival law hm hc]
  exact integral_congr_ae (hs.mono fun t ht => (void t ht).symm)

#print axioms threshold_area
#print axioms flux_as_average
#print axioms window_zero_area
#print axioms window_atomless
#print axioms threshold_as_time_average
#print axioms flux_as_time_average
#print axioms field_crossings
#print axioms threshold_moment
#print axioms flux_moment

end

end GaussianClocks.ClockIntegrals
