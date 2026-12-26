import ClockIntegrals
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic

/-! Unit normal marginals supply both single-time conditions of UnitFields.
No independence in time or between coordinates is needed for this step. -/

open MeasureTheory ProbabilityTheory Set Real Filter
namespace GaussianClocks.ClockIntegrals
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem normal_second (hx : μ.map X = gaussianReal 0 1) :
    (∫ x, X x ^ 2 ∂μ) = 1 := by
  have he (t : ℝ) : mgf X μ t = exp (t ^ 2 / 2) := by simp [mgf_gaussianReal hx]
  have ht : integrableExpSet X μ = univ := by
    apply eq_univ_of_forall
    intro t
    exact Integrable.of_integral_ne_zero ((he t).trans_ne (exp_pos _).ne')
  have hz : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp [ht]
  have hd (t : ℝ) : HasDerivAt (mgf X μ) (exp (t ^ 2 / 2) * t) t := by
    rw [funext he]
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
    norm_num
  have hd' : deriv (mgf X μ) = fun t => exp (t ^ 2 / 2) * t :=
    funext fun t => (hd t).deriv
  have h := ((hd 0).mul (hasDerivAt_id' (0:ℝ))).deriv
  rw [funext he] at h
  have hi := iteratedDeriv_mgf_zero hz 2
  rw [show (2 : ℕ) = 0+1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, hd'] at hi
  simpa [Pi.pow_apply] using hi.symm.trans h

theorem normal_nonzero (hm : Measurable X) (hx : μ.map X = gaussianReal 0 1) :
    ∀ᵐ x ∂μ, X x ≠ 0 := by
  apply (ae_map_iff hm.aemeasurable (p := fun x => x ≠ 0)
    (measurableSet_singleton (0:ℝ)).compl).mp
  rw [hx]
  apply (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
  change ∀ᵐ x : ℝ ∂volume, x ≠ 0
  simp [ae_iff]

variable {d : ℕ}

def normalFields (hd : 0 < d) (Z : Fin d → ℝ × Ω → ℝ)
    (hm : ∀ i, Measurable (Z i))
    (hp : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => Z i (t, ω)))
    (hl : ∀ i t, μ.map (fun ω => Z i (t, ω)) = gaussianReal 0 1) :
    UnitFields μ d where
  Z := Z
  measurable := hm
  second i t := normal_second (hl i t)
  paths := hp
  nonzero := ⟨⟨0, hd⟩, fun t => normal_nonzero
    ((hm _).comp (measurable_const.prodMk measurable_id)) (hl _ t)⟩

theorem regular_normal (hd : 0 < d) (Z : Fin d → ℝ × Ω → ℝ)
    (hm : ∀ i, Measurable (Z i))
    (hp : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => Z i (t, ω)))
    (hl : ∀ i t, μ.map (fun ω => Z i (t, ω)) = gaussianReal 0 1) :
    Regular (normalFields hd Z hm hp hl).rate :=
  (normalFields hd Z hm hp hl).regular

#print axioms normal_second
#print axioms normal_nonzero
#print axioms regular_normal
end
end GaussianClocks.ClockIntegrals
