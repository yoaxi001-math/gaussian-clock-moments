import Cancellation
import TailOffset
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
Instantiate the special functions in Sections 6 and 6.1. The hypotheses
on a generic function in the two earlier modules are discharged here.
-/
open MeasureTheory
namespace GaussianClocks
namespace Cancellation

/-- The beta quotient in the leading coefficient is an actual integral. -/
theorem beta_factor {α : ℝ} {u : ℂ} (h : 0 < u.re) (hu : u.re < α) :
    Complex.Gamma u * Complex.Gamma (α - u) / Complex.Gamma α =
    Complex.betaIntegral u (α - u) := by
  have hp : 0 < ((α : ℂ) - u).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact sub_pos.mpr hu
  have hn : Complex.Gamma (α : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.ofReal_re]; exact h.trans hu)
  rw [Complex.Gamma_mul_Gamma_eq_betaIntegral h hp, add_sub_cancel, mul_div_cancel_left₀ _ hn]

theorem beta_factor_nonzero {α : ℝ} {u : ℂ} (h : 0 < u.re) (hu : u.re < α) :
    Complex.betaIntegral u (α - u) ≠ 0 := by
  have hp : 0 < ((α : ℂ) - u).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact sub_pos.mpr hu
  rw [← beta_factor h hu]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h)
      (Complex.Gamma_ne_zero_of_re_pos hp))
      (Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.ofReal_re]; exact h.trans hu))

/-- Both multipliers are nonzero with Mathlib's complex gamma function. -/
theorem actual_harmonic_nonzero
    {α m a ε : ℝ} (ha : 0 < α) (hm : 3 < m) (hp : 0 < critical α m)
    (hbase : 0 < a) (he : 0 < ε) (hu : ε ≤ gap α m * (m - 3) / m)
    (β : ℝ) (j : ℕ) {c : ℂ} (hc : c ≠ 0) :
    let z := mode m ε β j
    let D := coeff Complex.Gamma α m a z c
    D ≠ 0 ∧ D / Complex.Gamma (α + k α m z) ≠ 0 :=
  harmonic_nonzero (fun _ hw => Complex.Gamma_ne_zero_of_re_pos hw)
    ha hm hp hbase he hu β j hc

/-- The full gamma multiplier used on a single harmonic is the defining
Laplace integral throughout the open right half-plane. -/
theorem mellin_factor {z : ℂ} (hz : 0 < z.re) :
    (∫ v in Set.Ioi (0 : ℝ), (Real.exp (-v) : ℂ) * (v : ℂ) ^ (z - 1)) =
      Complex.Gamma z ∧ Complex.Gamma z ≠ 0 :=
  ⟨(Complex.Gamma_eq_integral hz).symm, Complex.Gamma_ne_zero_of_re_pos hz⟩
end Cancellation

namespace Tail
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ}

/-- The fractional moment follows from a second moment bound.
This avoids requiring a separate integrability assumption at the tail index. -/
theorem intermediate_moment (hz : ∀ᵐ x ∂μ, 0 ≤ Z x)
    (hm : AEStronglyMeasurable Z μ) (h₂ : Integrable (fun x => (Z x)^2) μ)
    {q : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 2) : Integrable (fun x => Z x ^ q) μ := by
  refine ((integrable_const (1 : ℝ)).add h₂).mono'
    (hm.aemeasurable.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hz] with x hx
  change ‖Z x ^ q‖ ≤ 1 + Z x ^ 2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  rcases le_total (Z x) 1 with h | h
  · exact (Real.rpow_le_one hx h hq).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have a := Real.rpow_le_rpow_of_exponent_le h hq₂
    rw [Real.rpow_two] at a
    exact a.trans (le_add_of_nonneg_left zero_le_one)

/-- Algebraic source of the exponent strip at the first tail scale. -/
theorem exponent_strip {m ω : ℝ} (hm : 3 < m) (hw : 0 < ω)
    (he : ω * (m - 3) / m < m - 3) : 1 < 1 + ω / m ∧ 1 + ω / m < 2 := by
  have hm0 : 0 < m := by linarith
  have hlt : ω < m := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m - 3 by linarith)
    rw [mul_comm m (m - 3)]
    exact (div_lt_iff₀ hm0).mp he
  exact ⟨lt_add_of_pos_right _ (div_pos hw hm0), by linarith [(div_lt_one hm0).mpr hlt]⟩

/-- Sign of the actual real gamma coefficient at the first tail scale. -/
theorem actual_tail_negative {p m a ω : ℝ}
    (α : ℝ) (hp : 0 < p) (hm : 3 < m) (ha : 0 < a)
    (hw : 0 < ω) (he : ω * (m - 3) / m < m - 3)
    (hz : ∀ᵐ x ∂μ, 0 ≤ Z x) (mean : 0 < ∫ x, Z x ∂μ)
    (h₂ : Integrable (fun x => (Z x)^2) μ) :
    let q := 1 + ω / m;
    -(p / m) * a ^ (-α) * Real.Gamma (-q) * (∫ x, Z x ^ q ∂μ) < 0 := by
  have hq := exponent_strip hm hw he
  have hZ : Integrable Z μ := by
    by_contra h
    exact mean.ne' (integral_undef h)
  exact coefficient_negative α hp (by linarith) ha hq.1 hq.2
    (fun _ h => Real.Gamma_pos_of_pos h) (fun _ h => Real.Gamma_add_one h) hz mean
    (intermediate_moment hz hZ.aestronglyMeasurable h₂ (by linarith [hq.1]) hq.2.le)
end Tail

#print axioms Cancellation.beta_factor
#print axioms Cancellation.beta_factor_nonzero
#print axioms Cancellation.actual_harmonic_nonzero
#print axioms Cancellation.mellin_factor
#print axioms Tail.intermediate_moment
#print axioms Tail.exponent_strip
#print axioms Tail.actual_tail_negative
end GaussianClocks
