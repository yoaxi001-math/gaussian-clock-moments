import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Strict covariance ordering for the scale mixtures used in Theorem 8.
The mixing measure may have atoms. The proof uses a supporting line
of the exponential and the equality case for ordered real integrals.
-/

open MeasureTheory

namespace GaussianClocks.Covariance

noncomputable section

def mixture (μ : Measure ℝ) (h : ℝ) : ℝ :=
  ∫ u, Real.exp ((-(h ^ 2) / 2) * u) ∂μ

def tangent (q u : ℝ) : ℝ :=
  Real.exp q * (q * (u - 1) + 1)

theorem tangent_le (q u : ℝ) : tangent q u ≤ Real.exp (q * u) := by
  calc
    _ ≤ Real.exp q * Real.exp (q * (u - 1)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos q).le
    _ = _ := by rw [← Real.exp_add, show q + q * (u - 1) = q * u by ring]

theorem tangent_lt {q u : ℝ} (hq : q ≠ 0) (hu : u ≠ 1) :
    tangent q u < Real.exp (q * u) := by
  calc
    _ < Real.exp q * Real.exp (q * (u - 1)) :=
      mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero hq (sub_ne_zero.mpr hu)))
        (Real.exp_pos q)
    _ = _ := by rw [← Real.exp_add, show q + q * (u - 1) = q * u by ring]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integral_tangent (q : ℝ) (hi : Integrable (fun u : ℝ => u) μ)
    (hm : ∫ u, u ∂μ = 1) :
    Integrable (tangent q) μ ∧ (∫ u, tangent q u ∂μ) = Real.exp q := by
  have one : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have dif : Integrable (fun u : ℝ => u - 1) μ := hi.sub one
  have lin : Integrable (fun u : ℝ => q * (u - 1)) μ := dif.const_mul q
  refine ⟨(lin.add one).const_mul _, ?_⟩
  unfold tangent
  rw [integral_const_mul, integral_add lin one, integral_const_mul, integral_sub hi one, hm]
  simp

theorem integrable_exp_scale {q : ℝ} (hq : q ≤ 0) (hs : ∀ᵐ u ∂μ, 0 ≤ u) :
    Integrable (fun u : ℝ => Real.exp (q * u)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · filter_upwards [hs] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hq hu)

/-- The equality case characterizes a zero lag or a degenerate mixing law. -/
theorem mixture_comparison (hs : ∀ᵐ u ∂μ, 0 ≤ u)
    (hi : Integrable (fun u : ℝ => u) μ) (hm : ∫ u, u ∂μ = 1) (h : ℝ) :
    Real.exp (-(h ^ 2) / 2) ≤ mixture μ h ∧
    (Real.exp (-(h ^ 2) / 2) = mixture μ h ↔ h = 0 ∨ ∀ᵐ u ∂μ, u = 1) := by
  let q : ℝ := -(h ^ 2) / 2
  have hq : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have he := integrable_exp_scale hq hs
  obtain ⟨ht, hline⟩ := integral_tangent q hi hm
  have bound : tangent q ≤ᵐ[μ] (fun u => Real.exp (q * u)) := ae_of_all μ (tangent_le q)
  change Real.exp q ≤ (∫ u, Real.exp (q * u) ∂μ) ∧
    (Real.exp q = (∫ u, Real.exp (q * u) ∂μ) ↔ _)
  rw [← hline, integral_eq_iff_of_ae_le ht he bound]
  refine ⟨integral_mono_ae ht he bound, ?_⟩
  constructor
  · intro heq
    by_cases hh : h = 0
    · exact Or.inl hh
    right
    have hn : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hh)) (by norm_num)
    filter_upwards [heq] with u hu
    exact by_contra fun hne => (tangent_lt hn hne).ne hu
  · rintro (hzero | hdeg)
    · exact ae_of_all μ (fun u => by simp [tangent, q, hzero])
    · filter_upwards [hdeg] with u hu
      simp [tangent, hu]

/-- The strict ordering in the covariance construction. -/
theorem strict_order (hs : ∀ᵐ u ∂μ, 0 ≤ u)
    (hi : Integrable (fun u : ℝ => u) μ) (hm : ∫ u, u ∂μ = 1)
    (hnd : ¬ (∀ᵐ u ∂μ, u = 1)) {h : ℝ} (hh : h ≠ 0) :
    0 < Real.exp (-(h ^ 2) / 2) ∧ Real.exp (-(h ^ 2) / 2) < mixture μ h := by
  obtain ⟨hle, heq⟩ := mixture_comparison hs hi hm h
  exact ⟨Real.exp_pos _, lt_of_le_of_ne hle (fun e => (heq.mp e).elim hh hnd)⟩

#print axioms mixture_comparison
#print axioms strict_order

end

end GaussianClocks.Covariance
