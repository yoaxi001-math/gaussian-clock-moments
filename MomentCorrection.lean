import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Compensation on [1,2) and [2,3) in the construction for Theorem 8.
The result applies to a complex tail with integrable first moment.
It does not use a formula for the tail or assume a specific cutoff.
-/

open MeasureTheory Set

namespace GaussianClocks.MomentCorrection

noncomputable section

def block (a : ℝ) (z : ℂ) : ℝ → ℂ := (Ico a (a + 1)).indicator (fun _ => z)

def weighted (g : ℝ → ℂ) (u : ℝ) := (u : ℂ) * g u

theorem coord_integral (a b : ℝ) :
    (∫ x in a..b, x) = b * b / 2 - a * a / 2 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x * x / 2) (f' := fun x : ℝ => x)
  · intro x _
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const (2 : ℝ)
    rw [show (1 : ℝ) * x + x * 1 = 2 * x by ring, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  · exact continuous_id.intervalIntegrable _ _

theorem block_integrable (a : ℝ) (z : ℂ) : Integrable (block a z) := by
  rw [block, integrable_indicator_iff measurableSet_Ico]
  exact continuous_const.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem block_mass (a : ℝ) (z : ℂ) : (∫ u, block a z u) = z := by
  unfold block
  rw [integral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
    intervalIntegral.integral_const, show a + 1 - a = 1 by ring, one_smul]

theorem weighted_block (a : ℝ) (z : ℂ) :
    weighted (block a z) =
      (Ico a (a + 1)).indicator (fun u : ℝ => (u : ℂ) * z) := by
  funext u
  by_cases hu : u ∈ Ico a (a + 1) <;> simp [weighted, block, hu]

theorem weighted_integrable (a : ℝ) (z : ℂ) : Integrable (weighted (block a z)) := by
  rw [weighted_block, integrable_indicator_iff measurableSet_Ico]
  exact (Complex.continuous_ofReal.mul continuous_const).integrableOn_Icc.mono_set
    Ico_subset_Icc_self

theorem block_moment (a : ℝ) (z : ℂ) :
    (∫ u, weighted (block a z) u) = ((a : ℂ) + 1 / 2) * z := by
  rw [weighted_block, integral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    integral_mul_const, integral_complex_ofReal,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1), coord_integral]
  push_cast
  ring

def corrected (g : ℝ → ℂ) (A B : ℂ) (u : ℝ) :=
  g u + block 1 (B - 5 * A / 2) u + block 2 (3 * A / 2 - B) u

theorem weighted_corrected (g : ℝ → ℂ) (A B : ℂ) :
    weighted (corrected g A B) = fun u =>
      weighted g u + weighted (block 1 (B - 5 * A / 2)) u +
        weighted (block 2 (3 * A / 2 - B)) u := by
  funext u
  simp only [corrected, weighted, mul_add]

/-- Both integrability hypotheses on g are essential when interpreting
the integral identities.  A and B denote its actual moments. -/
theorem correct_moments {g : ℝ → ℂ} (hg : Integrable g) (hw : Integrable (weighted g))
    {A B : ℂ} (hA : (∫ u, g u) = A) (hB : (∫ u, weighted g u) = B) :
    Integrable (corrected g A B) ∧ Integrable (weighted (corrected g A B)) ∧
    (∫ u, corrected g A B u) = 0 ∧ (∫ u, weighted (corrected g A B) u) = 0 := by
  have h₁ := block_integrable 1 (B - 5 * A / 2)
  have h₂ := block_integrable 2 (3 * A / 2 - B)
  have w₁ := weighted_integrable 1 (B - 5 * A / 2)
  have w₂ := weighted_integrable 2 (3 * A / 2 - B)
  rw [weighted_corrected]
  refine ⟨(hg.add h₁).add h₂, (hw.add w₁).add w₂, ?_, ?_⟩
  · unfold corrected
    rw [integral_add _ h₂, integral_add hg h₁, hA, block_mass, block_mass]
    · ring
    · exact hg.add h₁
  · rw [integral_add _ w₂, integral_add hw w₁, hB, block_moment, block_moment]
    · push_cast
      ring
    · exact hw.add w₁

#print axioms correct_moments

end

end GaussianClocks.MomentCorrection
