import GammaProduct

/-! Absolute convergence of the nonnegative spectral series from the trace.
The final transfer statement needs only equality of laws, not a pathwise
series expansion on the Gaussian field's probability space. -/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace GaussianClocks.GammaProduct
noncomputable section

theorem gamma_mean {a : ℝ} (ha : 0 < a) : (∫ x, x ∂gammaMeasure a 1) = a := by
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, gammaPDF a 1 x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm hf]
  let g := fun x : ℝ => x ^ ((a + 1) - 1) * exp (-(1 * x))
  have he : (fun x => (gammaPDF a 1 x).toReal • x) =
      fun x => (1 / Gamma a) * (Ioi 0).indicator g x := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos _), smul_eq_mul]
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [gammaPDFReal, not_le.mpr h, not_lt.mpr h.le]
    · simp
    · simp only [gammaPDFReal, if_pos h.le, one_rpow, indicator_of_mem (mem_Ioi.mpr h), g,
        add_sub_cancel_right]
      have hh : x ^ (a-1) * x = x ^ a := by
        rw [← rpow_add_one h.ne', sub_add_cancel]
      rw [mul_right_comm, mul_assoc _ _ x, hh, mul_assoc]
  rw [he, integral_const_mul, integral_indicator measurableSet_Ioi]
  unfold g
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by positivity) one_pos, Gamma_add_one ha.ne',
    div_one, one_rpow, one_mul]
  field_simp [(Gamma_pos_of_pos ha).ne']

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem spectral_summable {a : ℝ} {w : ℕ → ℝ} {Y : ℕ → Ω → ℝ}
    (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) (htr : Summable w)
    (hm : ∀ i, Measurable (Y i)) (hy : ∀ i, μ.map (Y i) = gammaMeasure a 1) :
    ∀ᵐ x ∂μ, Summable (fun i => w i * Y i x) := by
  let f := fun i x => w i * Y i x
  have he (i : ℕ) : (∫ x, Y i x ∂μ) = a := by
    rw [← integral_map (hm i).aemeasurable (f := fun x => x)
      measurable_id.aestronglyMeasurable, hy i, gamma_mean ha]
  have hi (i : ℕ) : Integrable (f i) μ :=
    (Integrable.of_integral_ne_zero ((he i).trans_ne ha.ne')).const_mul (w i)
  have hb (i : ℕ) : (∫⁻ x, ‖f i x‖ₑ ∂μ) = ENNReal.ofReal (w i * a) := by
    have hp : ∀ᵐ x ∂μ, 0 ≤ f i x :=
      (gamma_nonneg (hm i) (hy i)).mono fun _ h => mul_nonneg (hw i) h
    have hc : (∫ x, ‖f i x‖ ∂μ) = w i * a := by
      rw [integral_congr_ae (show (fun x => ‖f i x‖) =ᵐ[μ] f i from
        hp.mono fun _ h => norm_of_nonneg h)]
      unfold f
      rw [integral_const_mul, he]
    rw [← hc, ofReal_integral_norm_eq_lintegral_enorm (hi i)]
  have hfm (i : ℕ) : AEMeasurable (‖f i ·‖ₑ) μ := (hi i).1.enorm
  have ht : (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hfm]
    simp_rw [hb]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hw i) ha.le) (htr.mul_right a)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hfm) ht] with x hx
  apply Summable.of_norm
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun i => ‖f i x‖₊)).mp hx.ne

theorem laplace_of_spectral_law [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {X : Ω' → ℝ}
    {a s : ℝ} {w : ℕ → ℝ} {Y : ℕ → Ω → ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (htr : Summable w)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (hy : ∀ i, μ.map (Y i) = gammaMeasure a 1)
    (hx : Measurable X) (hlaw : ν.map X = μ.map (fun x => ∑' i, w i * Y i x)) :
    (∫ x, exp (-s * X x) ∂ν) = (∏' i, (1 + s * w i)) ^ (-a) := by
  have h := spectral_summable ha hw htr hm hy
  have hf : AEMeasurable (fun x => ∑' i, w i * Y i x) μ := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop _ (h.mono fun _ h' =>
      h'.hasSum.tendsto_sum_nat)
    intro n
    exact (show Measurable (fun x => ∑ i ∈ Finset.range n, w i * Y i x) by fun_prop).aemeasurable
  have hc : Continuous (fun x => exp (-s * x)) := by fun_prop
  rw [← integral_map hx.aemeasurable hc.aestronglyMeasurable, hlaw,
    integral_map hf hc.aestronglyMeasurable]
  exact series_laplace ha hs hw htr hm hi hy (h.mono fun _ h' => h'.hasSum)

#print axioms gamma_mean
#print axioms spectral_summable
#print axioms laplace_of_spectral_law
end
end GaussianClocks.GammaProduct
