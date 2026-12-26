import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Theorem 5 at zero.  We prove the cancellation of the two poles in (4.8)
for an actual random variable.  The assumptions on Z are just positivity
a.e., integrability of Z and of its reciprocal.  No asymptotic expansion
of the two clock moments is assumed in this file.
-/
open Real MeasureTheory Filter Topology
namespace GaussianClocks.Mellin

noncomputable section

def leading (α κ : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  Gamma r * m r + κ ^ (-r) * Gamma (α + r) * Gamma (-r) / Gamma α

def regular (α κ : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  Gamma (r + 1) * m r - κ ^ (-r) * Gamma (α + r) * Gamma (-r + 1) / Gamma α

def psi (α : ℝ) := deriv Gamma α / Gamma α

/-- The recurrence clears both poles with the same factor r. -/
theorem regular_eq (α κ : ℝ) (m : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    regular α κ m r = r * leading α κ m r := by
  unfold regular leading
  rw [Gamma_add_one hr, Gamma_add_one (neg_ne_zero.mpr hr)]
  ring

theorem hasDerivAt_pow_neg {z : ℝ} (hz : 0 < z) (t : ℝ) :
    HasDerivAt (fun u : ℝ => z ^ (-u)) (-(z ^ (-t) * log z)) t := by
  have h := (hasDerivAt_const t z).rpow (hasDerivAt_id' t).neg hz
  simpa only [zero_mul, neg_mul, one_mul, zero_add] using h

theorem regular_deriv {α κ d : ℝ} {m : ℝ → ℝ}
    (ha : 0 < α) (hk : 0 < κ) (h0 : m 0 = 1) (hm : HasDerivAt m d 0) :
    HasDerivAt (regular α κ m) (log κ - 2 * eulerMascheroniConstant - psi α + d) 0 := by
  have hG := (Real.differentiableAt_Gamma (s := α) (fun k =>
    ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans_lt ha).ne')).hasDerivAt
  have h₁ : HasDerivAt (fun r : ℝ => Gamma (r+1)) (-eulerMascheroniConstant) 0 := by
    have h := Real.hasDerivAt_Gamma_one
    rw [show (1:ℝ) = (fun r : ℝ => r + 1) 0 by norm_num] at h
    simpa [Function.comp_def] using h.comp 0 ((hasDerivAt_id' (0:ℝ)).add_const 1)
  have h₂ : HasDerivAt (fun r : ℝ => Gamma (-r+1)) eulerMascheroniConstant 0 := by
    conv at h₁ => rhs; rw [← neg_zero]
    simpa [Function.comp_def] using h₁.comp 0 (show HasDerivAt (fun r : ℝ => -r) (-1) 0 from
      (hasDerivAt_id' (0:ℝ)).neg)
  have h₃ : HasDerivAt (fun r => Gamma (α+r)) (deriv Gamma α) (0:ℝ) := by
    conv at hG => rhs; rw [← add_zero α]
    simpa [Function.comp_def] using hG.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add α)
  have h := (h₁.mul hm).sub ((((hasDerivAt_pow_neg hk 0).mul h₃).mul h₂).div_const (Gamma α))
  unfold regular psi
  convert h using 1
  simp only [h0, neg_zero, zero_add, add_zero, rpow_zero, Gamma_one]
  have hpos := (Gamma_pos_of_pos ha).ne'
  field_simp
  ring

theorem pole_limit {α κ d : ℝ} {m : ℝ → ℝ}
    (ha : 0 < α) (hk : 0 < κ) (h0 : m 0 = 1) (hm : HasDerivAt m d 0) :
    Tendsto (leading α κ m) (𝓝[≠] 0)
      (𝓝 (log κ - 2 * eulerMascheroniConstant - psi α + d)) := by
  have hz : regular α κ m 0 = 0 := by
    simp [regular, h0, Gamma_one, (Gamma_pos_of_pos ha).ne']
  apply (regular_deriv ha hk h0 hm).tendsto_slope_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : r ≠ 0 := hr
  simp only [zero_add, hz, sub_zero, smul_eq_mul, regular_eq α κ m hn,
    inv_mul_cancel_left₀ hn]


/-- Uniform integrable majorant for differentiating a negative moment
at zero. The same two ordinary moments suffice for both signs of r. -/
theorem log_bound {z r : ℝ} (hz : 0 < z) (hr : |r| < 1/2) :
    ‖-(z ^ (-r) * log z)‖ ≤ 2 * (z + z⁻¹) := by
  have ha : log z * (-r) ≤ |log z| / 2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left hr.le (abs_nonneg (log z))]
  have hx : exp |log z| ≤ z + z⁻¹ := by
    rcases le_total 0 (log z) with h | h
    · rw [abs_of_nonneg h, exp_log hz]
      exact le_add_of_nonneg_right (inv_pos.mpr hz).le
    · rw [abs_of_nonpos h, exp_neg, exp_log hz]
      exact le_add_of_nonneg_left hz.le
  rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hz _),
    rpow_def_of_pos hz]
  calc
    exp (log z * -r) * |log z| ≤ exp (|log z| / 2) * (2 * exp (|log z| / 2)) := by
      exact mul_le_mul (exp_le_exp.mpr ha)
        (by linarith [add_one_le_exp (|log z| / 2)]) (abs_nonneg _) (exp_pos _).le
    _ = 2 * exp |log z| := by
      rw [mul_left_comm, ← exp_add, add_halves]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ}

def moment (μ : Measure Ω) (Z : Ω → ℝ) (r : ℝ) := ∫ x, Z x ^ (-r) ∂μ

theorem moment_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) :
    moment μ Z 0 = 1 := by
  simp [moment]

theorem moment_derivative (hz : ∀ᵐ x ∂μ, 0 < Z x) (hi : Integrable Z μ)
    (hj : Integrable (fun x => (Z x)⁻¹) μ) :
    Integrable (fun x => log (Z x)) μ ∧
      HasDerivAt (moment μ Z) (-(∫ x, log (Z x) ∂μ)) 0 := by
  let F := fun (r : ℝ) (x : Ω) => Z x ^ (-r)
  let G := fun (r : ℝ) (x : Ω) => -(Z x ^ (-r) * log (Z x))
  let B := fun x => 2 * (Z x + (Z x)⁻¹)
  have hd : ∀ᵐ x ∂μ, ∀ r ∈ Metric.ball (0:ℝ) (1/2), HasDerivAt (fun t => F t x)
      (G r x) r := hz.mono fun _ hx r _ => hasDerivAt_pow_neg hx r
  have bd : ∀ᵐ x ∂μ, ∀ r ∈ Metric.ball (0:ℝ) (1/2), ‖G r x‖ ≤ B x := by
    filter_upwards [hz] with x hx
    intro r hr
    apply log_bound hx
    simpa [Metric.mem_ball, Real.dist_eq] using hr
  have fm : ∀ᶠ r in 𝓝 (0:ℝ), AEStronglyMeasurable (F r) μ :=
    Eventually.of_forall fun r => (hi.aemeasurable.pow_const (-r)).aestronglyMeasurable
  have fi : Integrable (F 0) μ := by simp [F]
  have gm : AEStronglyMeasurable (G 0) μ := by
    simpa [G] using hi.aemeasurable.log.aestronglyMeasurable.neg
  have bi : Integrable B μ := (hi.add hj).const_mul 2
  obtain ⟨hint,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (by norm_num : (0:ℝ) < 1/2) fm fi gm bd bi hd
  have hl : Integrable (fun x => -log (Z x)) μ := by simpa [G] using hint
  refine ⟨?_, by simpa [G, F, moment, integral_neg] using hder⟩
  convert hl.neg using 1
  funext x
  simp

/-- The removable value in (4.8), with κ = A₀ S. This is a limit in r
at fixed S, and asserts no uniform error estimate for the clock kernel. -/
theorem endpoint_constant {α A S : ℝ} (ha : 0 < α) (hA : 0 < A) (hS : 0 < S)
    (hz : ∀ᵐ x ∂μ, 0 < Z x) (hi : Integrable Z μ)
    (hj : Integrable (fun x => (Z x)⁻¹) μ) :
    Tendsto (leading α (A * S) (moment μ Z)) (𝓝[≠] 0)
      (𝓝 (log S + (log A - 2 * eulerMascheroniConstant - psi α - ∫ x, log (Z x) ∂μ))) := by
  have h := pole_limit ha (mul_pos hA hS) (moment_zero μ Z) (moment_derivative hz hi hj).2
  rw [log_mul hA.ne' hS.ne'] at h
  convert h using 2
  ring

#print axioms regular_eq
#print axioms regular_deriv
#print axioms pole_limit
#print axioms log_bound
#print axioms moment_derivative
#print axioms endpoint_constant

end
end GaussianClocks.Mellin
