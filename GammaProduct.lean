import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
Section 2. Evaluation of the Laplace transform after the spectral
representation. No coupling of the random variables at different times
is needed. The identification of the field with this spectral law is
a separate step.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace GaussianClocks.GammaProduct

noncomputable section

theorem gamma_laplace {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    (∫ x, exp (-c * x) ∂gammaMeasure a 1) = (1 + c) ^ (-a) := by
  have hp : 0 < 1 + c := by positivity
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, gammaPDF a 1 x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm hf]
  let g := fun x : ℝ => x ^ (a - 1) * exp (-((1 + c) * x))
  have he : (fun x => (gammaPDF a 1 x).toReal • exp (-c * x)) =
      fun x => (1 / Gamma a) * (Ici 0).indicator g x := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos _), smul_eq_mul]
    by_cases h : 0 ≤ x
    · simp only [gammaPDFReal, if_pos h, one_rpow, one_mul, indicator_of_mem (mem_Ici.mpr h), g]
      rw [mul_assoc, ← exp_add, show -x + -c * x = -((1 + c) * x) by ring]
      ring
    · simp [gammaPDFReal, h]
  rw [he, integral_const_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  unfold g
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha hp, one_div (1 + c), inv_rpow hp.le, rpow_neg hp.le]
  field_simp [(Gamma_pos_of_pos ha).ne']

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_laplace [Fintype ι] {a s : ℝ} {w : ι → ℝ} {Y : ι → Ω → ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (hy : ∀ i, μ.map (Y i) = gammaMeasure a 1) :
    (∫ x, exp (-s * ∑ i, w i * Y i x) ∂μ) = (∏ i, (1 + s * w i)) ^ (-a) := by
  let f := fun (i : ι) (x : ℝ) => exp (-(s * w i) * x)
  let F := fun x : ι → ℝ => ∏ i, f i (x i)
  let U := fun x i => Y i x
  have hu : Measurable U := measurable_pi_lambda _ hm
  have hF : Continuous F := by unfold F f; fun_prop
  have law : μ.map U = Measure.pi (fun _ : ι => gammaMeasure a 1) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi
    simp_rw [hy] at h
    exact h
  have hmul : (fun x => exp (-s * ∑ i, w i * Y i x)) = fun x => F (U x) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    simp [f, U, mul_assoc]
  rw [hmul, ← integral_map hu.aemeasurable hF.aestronglyMeasurable, law]
  have hpi : (∫ x : ι → ℝ, F x ∂Measure.pi (fun _ : ι => gammaMeasure a 1)) =
      ∏ i, ∫ x, f i x ∂gammaMeasure a 1 := by
    letI : MeasureSpace ℝ := { volume := gammaMeasure a 1 }
    letI : IsProbabilityMeasure (volume : Measure ℝ) := isProbabilityMeasureGamma ha one_pos
    exact integral_fintype_prod_eq_prod ι (E := fun _ => ℝ) f
  rw [hpi, ← Real.finset_prod_rpow _ _ (fun i _ => add_nonneg zero_le_one (mul_nonneg hs (hw i)))]
  exact Finset.prod_congr rfl fun i _ => gamma_laplace ha (mul_nonneg hs (hw i))

omit [IsProbabilityMeasure μ] in
theorem gamma_nonneg {a : ℝ} {Y : Ω → ℝ} (hm : Measurable Y)
    (hy : μ.map Y = gammaMeasure a 1) : ∀ᵐ x ∂μ, 0 ≤ Y x := by
  apply (ae_map_iff hm.aemeasurable (p := fun x => 0 ≤ x) measurableSet_Ici).mp
  rw [hy, ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext; simp, gammaMeasure,
    withDensity_apply _ measurableSet_Iio, lintegral_gammaPDF_of_nonpos le_rfl]

/-- A summable nonnegative spectrum gives a convergent, strictly
positive product. Its real logarithm is the sum of the scalar logs. -/
theorem spectral_product {s : ℝ} {w : ℕ → ℝ} (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (htr : Summable w) :
    HasProd (fun i => 1 + s * w i) (exp (∑' i, log (1 + s * w i))) := by
  have hp (i : ℕ) : 0 < 1 + s * w i := by have := hw i; positivity
  have hl : Summable (fun i => log (1 + s * w i)) :=
    Summable.of_nonneg_of_le (fun i => log_nonneg (le_add_of_nonneg_right (mul_nonneg hs (hw i))))
      (fun i => by simpa using log_le_sub_one_of_pos (hp i)) (htr.mul_left s)
  have h := (Real.continuous_exp.tendsto _).comp hl.hasSum
  change Tendsto (fun t : Finset ℕ => ∏ i ∈ t, (1 + s * w i)) atTop _
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply, Real.exp_sum, exp_log (hp _)]

/-- Formula (2.1) under the spectral law on any probability space.
Here X is represented by the convergent series almost surely. -/
theorem series_laplace {a s : ℝ} {w : ℕ → ℝ} {Y : ℕ → Ω → ℝ} {X : Ω → ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (htr : Summable w)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (hy : ∀ i, μ.map (Y i) = gammaMeasure a 1)
    (hx : ∀ᵐ x ∂μ, HasSum (fun i => w i * Y i x) (X x)) :
    (∫ x, exp (-s * X x) ∂μ) = (∏' i, (1 + s * w i)) ^ (-a) := by
  let f := fun (n : ℕ) x => exp (-s * ∑ i ∈ Finset.range n, w i * Y i x)
  have hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Y i x :=
    ae_all_iff.mpr fun i => gamma_nonneg (hm i) (hy i)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    apply Measurable.aestronglyMeasurable
    unfold f
    fun_prop
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ (1 : ℝ) := by
    filter_upwards [hn] with x hx'
    rw [norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx' i))
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (exp (-s * X x))) := by
    filter_upwards [hx] with x h
    exact (Real.continuous_exp.tendsto _).comp (h.tendsto_sum_nat.const_mul (-s))
  have hlim := tendsto_integral_of_dominated_convergence _ hf (integrable_const (1 : ℝ)) hb hl
  have he (n : ℕ) : (∫ x, f n x ∂μ) = (∏ i ∈ Finset.range n, (1 + s * w i)) ^ (-a) := by
    have h := finite_laplace (ι := Fin n) (w := fun i => w i.val) ha hs (fun i => hw _)
      (fun i => hm i.val) (hi.precomp Fin.val_injective) (fun i => hy _)
    have he' (x : Ω) := Fin.sum_univ_eq_sum_range (fun i => w i * Y i x) n
    simpa only [f, he',
      Fin.prod_univ_eq_prod_range (fun i => 1 + s * w i) n] using h
  have hd := spectral_product hs hw htr
  rw [hd.tprod_eq]
  exact tendsto_nhds_unique hlim ((hd.tendsto_prod_nat.rpow_const
    (p := -a) (Or.inl (exp_pos _).ne')).congr (fun n => (he n).symm))

#print axioms spectral_product
#print axioms series_laplace
#print axioms gamma_laplace
#print axioms finite_laplace

end
end GaussianClocks.GammaProduct
