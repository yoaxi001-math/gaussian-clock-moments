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
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Laplace transform in the critical window

We work directly with the two Gamma terms in the uniform expansion.
The split and its small additive remainder are analytic inputs. This
file proves the critical-window limit of both terms together and
identifies the transform of the power-weighted clock.
-/

open Filter Real MeasureTheory Set
open scoped Topology

namespace GaussianClocks.CriticalWindow

noncomputable section

/-- Laplace transform of a uniform random variable on [0,1]. -/
def phi (δ : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, exp (-δ * u)

theorem phi_zero : phi 0 = 1 := by
  simp [phi, intervalIntegral.integral_const]

theorem phi_nonzero {δ : ℝ} (hδ : δ ≠ 0) : phi δ = (1 - exp (-δ)) / δ := by
  have he : phi δ = exp (-δ * 1) / (-δ) - exp (-δ * 0) / (-δ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => exp (-δ * u) / (-δ))
    · intro x _
      have hd := (((hasDerivAt_id' x).const_mul (-δ)).exp).div_const (-δ)
      rw [mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hδ)] at hd
      exact hd
    · exact (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [he, mul_one, mul_zero, exp_zero]
  ring

/-- The Mellin factor tends to one under two elementary moment bounds. -/
theorem inverse_moment_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hz : ∀ᵐ ω ∂μ, 0 < Z ω)
    (h₁ : Integrable Z μ) (h₂ : Integrable (fun ω => (Z ω)⁻¹) μ) :
    Tendsto (fun r : ℝ => ∫ ω, Z ω ^ (-r) ∂μ) (𝓝 0) (𝓝 1) := by
  have ho : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, measureReal_univ_eq_one, one_smul]
  rw [← ho]
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => Z ω + (Z ω)⁻¹)
  · exact Eventually.of_forall fun r => (hZ.pow_const (-r)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with r hr
    filter_upwards [hz] with ω hw
    rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hw _)]
    rcases le_total 1 (Z ω) with h | h
    · have hu := rpow_le_rpow_of_exponent_le h (show -r ≤ 1 by linarith [hr.1])
      rw [Real.rpow_one] at hu
      exact hu.trans (le_add_of_nonneg_right (inv_nonneg.mpr hw.le))
    · have hu := rpow_le_rpow_of_exponent_ge hw h (show -1 ≤ -r by linarith [hr.2])
      rw [Real.rpow_neg hw.le 1, Real.rpow_one] at hu
      exact hu.trans (le_add_of_nonneg_left hw.le)
  · exact h₁.add h₂
  · filter_upwards [hz] with ω hw
    have h := (tendsto_const_nhds (x := Z ω)).rpow
      (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).neg (Or.inl hw.ne')
    simpa using h

/-- The two leading terms. They are used here only for nonzero r. -/
def leading (a κ : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  Gamma r * m r + κ ^ (-r) * Gamma (a + r) * Gamma (-r) / Gamma a

/-- Moment displacement when log log ρ is the large parameter. -/
def shift (δ ρ : ℝ) : ℝ := δ / log (log ρ)

theorem width_limit : Tendsto (fun ρ => log (log ρ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

theorem shift_limit (δ : ℝ) : Tendsto (shift δ) atTop (𝓝 0) :=
  width_limit.const_div_atTop δ

theorem gamma_cont {a : ℝ} (ha : 0 < a) : ContinuousAt Gamma a :=
  (differentiableAt_Gamma fun n => ne_of_gt
    (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg n)) ha)).continuousAt

/-- The displacement exactly produces the factor exp(-δ). -/
theorem scale_factor {A ρ : ℝ} (hA : 0 < A) (hρ : 1 < ρ)
    (hL : log (log ρ) ≠ 0) (δ : ℝ) :
    (A * log ρ) ^ (-shift δ ρ) = A ^ (-shift δ ρ) * exp (-δ) := by
  rw [Real.rpow_def_of_pos (mul_pos hA (log_pos hρ)), Real.rpow_def_of_pos hA,
    log_mul hA.ne' (log_pos hρ).ne', ← Real.exp_add]
  congr 1
  unfold shift
  field_simp
  ring

theorem remove_poles {a A δ ρ : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hδ : δ ≠ 0) (hρ : 1 < ρ) (hL : log (log ρ) ≠ 0) (m : ℝ → ℝ) :
    leading a (A * log ρ) m (shift δ ρ) / log (log ρ) =
    (Gamma (shift δ ρ + 1) * m (shift δ ρ) -
      A ^ (-shift δ ρ) * exp (-δ) * Gamma (a + shift δ ρ) *
        Gamma (-shift δ ρ + 1) / Gamma a) / δ := by
  have hr : shift δ ρ ≠ 0 := div_ne_zero hδ hL
  rw [leading, scale_factor hA hρ hL, Gamma_add_one hr, Gamma_add_one (neg_ne_zero.mpr hr)]
  have hg := (Gamma_pos_of_pos ha).ne'
  unfold shift
  field_simp
  ring

/-- The critical-window limit of the two terms together. -/
theorem leading_limit {a A δ : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hδ : δ ≠ 0) {m : ℝ → ℝ} (hm : Tendsto m (𝓝 0) (𝓝 1)) :
    Tendsto (fun ρ => leading a (A * log ρ) m (shift δ ρ) / log (log ρ))
      atTop (𝓝 (phi δ)) := by
  have hr := shift_limit δ
  have h₁ : Tendsto (fun ρ => shift δ ρ + 1) atTop (𝓝 1) := by
    simpa using hr.add_const 1
  have h₂ : Tendsto (fun ρ => -shift δ ρ + 1) atTop (𝓝 1) := by
    simpa using hr.neg.add_const 1
  have h₃ : Tendsto (fun ρ => a + shift δ ρ) atTop (𝓝 a) := by
    simpa using hr.const_add a
  have h₄ : Tendsto (fun ρ => A ^ (-shift δ ρ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := A)).rpow hr.neg (Or.inl hA.ne')
  have hfirst := ((gamma_cont one_pos).tendsto.comp h₁).mul (hm.comp hr)
  have hsecond := (((h₄.mul_const (exp (-δ))).mul ((gamma_cont ha).tendsto.comp h₃)).mul
    ((gamma_cont one_pos).tendsto.comp h₂)).div_const (Gamma a)
  have hh := (hfirst.sub hsecond).div_const δ
  rw [Gamma_one, one_mul, one_mul, mul_one, mul_div_cancel_right₀ _
    (Gamma_pos_of_pos ha).ne', ← phi_nonzero hδ] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), width_limit.eventually
    (eventually_gt_atTop (0 : ℝ))] with ρ hρ hl
  exact (remove_poles ha hA hδ hρ hl.ne' m).symm

/-- A bounded endpoint correction disappears after division by the width. -/
theorem endpoint_ratio {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun ρ => f ρ - log (log ρ)) atTop (𝓝 c)) :
    Tendsto (fun ρ => f ρ / log (log ρ)) atTop (𝓝 1) := by
  have ht := (h.div_atTop width_limit).add_const 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [width_limit.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hl
  rw [sub_div, div_self hl.ne', sub_add_cancel]

/-- Transfer along the moving order, including a normalization depending on r. -/
theorem window_ratio {a A δ : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hδ : δ ≠ 0) {m : ℝ → ℝ} (hm : Tendsto m (𝓝 0) (𝓝 1))
    {f g : ℝ → ℝ} (hg : Tendsto g (𝓝 0) (𝓝 1))
    (herr : Tendsto (fun ρ => f ρ - g (shift δ ρ) *
      leading a (A * log ρ) m (shift δ ρ)) atTop (𝓝 0)) :
    Tendsto (fun ρ => f ρ / log (log ρ)) atTop (𝓝 (phi δ)) := by
  have ht := (herr.div_atTop width_limit).add
    ((hg.comp (shift_limit δ)).mul (leading_limit ha hA hδ hm))
  rw [zero_add, one_mul] at ht
  apply ht.congr'
  filter_upwards with ρ
  simp only [Function.comp_apply]
  ring

/-- Multipliers for flux and threshold after removing their values at r = 0. -/
theorem clock_multipliers {p β : ℝ} (hp : 0 < p) (hb : 0 < 1 + β) (m : ℝ) :
    Tendsto (fun r : ℝ => (p + m * r) / p) (𝓝 0) (𝓝 1) ∧
    Tendsto (fun r : ℝ => (p + m * r) / p * Gamma (1 + β) / Gamma (1 + β + r))
      (𝓝 0) (𝓝 1) := by
  have hr := (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
  have hf : Tendsto (fun r : ℝ => (p + m * r) / p) (𝓝 0) (𝓝 1) := by
    simpa [hp.ne'] using ((hr.const_mul m).const_add p).div_const p
  have hx : Tendsto (fun r => 1 + β + r) (𝓝 0) (𝓝 (1 + β)) := by
    simpa using hr.const_add (1 + β)
  have hn := (Gamma_pos_of_pos hb).ne'
  have ht := (hf.mul_const (Gamma (1 + β))).div ((gamma_cont hb).tendsto.comp hx) hn
  rw [one_mul, div_self hn] at ht
  exact ⟨hf, ht⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The variable whose distribution is probed under the power weight. -/
def window (ρ m w : ℝ) : ℝ := -log (ρ * w ^ m) / log (log ρ)

theorem tilt_identity {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (δ p m : ℝ) :
    exp (-δ * window ρ m w) * w ^ p = ρ ^ shift δ ρ * w ^ (p + m * shift δ ρ) := by
  rw [window, log_mul hρ.ne' (rpow_pos_of_pos hw _).ne', log_rpow hw,
    rpow_def_of_pos hw p, rpow_def_of_pos hρ, rpow_def_of_pos hw, ← exp_add, ← exp_add]
  congr 1
  unfold shift
  ring

def moment (W : ℝ → Ω → ℝ) (ρ p : ℝ) : ℝ := ∫ ω, W ρ ω ^ p ∂μ

def scaled (W : ℝ → Ω → ℝ) (D : ℝ → ℝ) (p m ρ r : ℝ) : ℝ :=
  D ρ * (ρ ^ r * moment μ W ρ (p + m * r))

def weightedLT (W : ℝ → Ω → ℝ) (p m δ ρ : ℝ) : ℝ :=
  (∫ ω, exp (-δ * window ρ m (W ρ ω)) * W ρ ω ^ p ∂μ) / moment μ W ρ p

theorem weighted_ratio {W : ℝ → Ω → ℝ} {D : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ∀ᵐ ω ∂μ, 0 < W ρ ω) (hD : D ρ ≠ 0) (p m δ : ℝ) :
    weightedLT μ W p m δ ρ =
      scaled μ W D p m ρ (shift δ ρ) / scaled μ W D p m ρ 0 := by
  have he : (∫ ω, exp (-δ * window ρ m (W ρ ω)) * W ρ ω ^ p ∂μ) =
      ρ ^ shift δ ρ * moment μ W ρ (p + m * shift δ ρ) := by
    rw [moment, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with ω hω
    exact tilt_identity hρ hω δ p m
  rw [weightedLT, he, scaled, scaled, mul_div_mul_left _ _ hD,
    rpow_zero, one_mul, mul_zero, add_zero]

/-- Limit of the weighted transform for every fixed real test parameter.
The endpoint premise comes from the double-log calculation. For each
nonzero displacement one needs the expansion only along its own curve.
The statement does not use a continuity theorem for Laplace transforms. -/
theorem weighted_transform_limit
    {a A p m c : ℝ} (ha : 0 < a) (hA : 0 < A)
    {W : ℝ → Ω → ℝ} {D : ℝ → ℝ} (hw : ∀ᶠ ρ in atTop, ∀ᵐ ω ∂μ, 0 < W ρ ω)
    (hD : ∀ᶠ ρ in atTop, D ρ ≠ 0)
    {M g : ℝ → ℝ} (hM : Tendsto M (𝓝 0) (𝓝 1)) (hg : Tendsto g (𝓝 0) (𝓝 1))
    (h₀ : Tendsto (fun ρ => scaled μ W D p m ρ 0 - log (log ρ)) atTop (𝓝 c))
    (herr : ∀ δ : ℝ, δ ≠ 0 → Tendsto (fun ρ => scaled μ W D p m ρ (shift δ ρ) -
      g (shift δ ρ) * leading a (A * log ρ) M (shift δ ρ)) atTop (𝓝 0))
    (δ : ℝ) : Tendsto (weightedLT μ W p m δ) atTop (𝓝 (phi δ)) := by
  have hbase := endpoint_ratio (f := fun ρ => scaled μ W D p m ρ 0) h₀
  have htilt : Tendsto (fun ρ => scaled μ W D p m ρ (shift δ ρ) / log (log ρ))
      atTop (𝓝 (phi δ)) := by
    by_cases hδ : δ = 0
    · subst δ
      simpa only [phi_zero, shift, zero_div] using hbase
    · exact window_ratio ha hA hδ hM (f := fun ρ => scaled μ W D p m ρ (shift δ ρ))
        hg (herr δ hδ)
  have ht := htilt.div hbase one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hw, hD,
    width_limit.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hρ hω hd hl
  rw [weighted_ratio μ hρ hω hd]
  exact div_div_div_cancel_right₀ hl.ne' _ _

end

#print axioms phi_nonzero
#print axioms inverse_moment_limit
#print axioms remove_poles
#print axioms leading_limit
#print axioms window_ratio
#print axioms clock_multipliers
#print axioms weighted_ratio
#print axioms weighted_transform_limit

end GaussianClocks.CriticalWindow
