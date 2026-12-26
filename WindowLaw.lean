import CriticalWindow
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# From Laplace transforms to bounded continuous tests

Approximation is needed only on the support of the limiting law.
Two real exponential moments control the errors outside [0,1], so
the approximating laws need not be supported on that interval.
-/

open MeasureTheory Filter Real Set GaussianClocks.CriticalWindow
open scoped Topology Polynomial

namespace GaussianClocks.WindowLaw

noncomputable section

def e (d x : ℝ) := exp (-d * x)

def U : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

theorem uniform_exp (d : ℝ) : (∫ x, e d x ∂U) = phi d := by
  rw [phi, intervalIntegral.integral_of_le zero_le_one]
  rfl

def poly (p : ℝ[X]) (x : ℝ) := p.eval (exp (-x))

theorem growth (p : ℝ[X]) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ x n : ℝ, d ≤ n →
      |poly p x| ≤ C * exp (n * max (-x) 0) := by
  refine p.induction_on' (fun a b ha hb => ?_) fun k a => ?_
  · obtain ⟨A, d, hA, hd, h⟩ := ha
    obtain ⟨B, g, _, _, h'⟩ := hb
    refine ⟨A+B, max d g, ?_, hd.trans (le_max_left _ _), ?_⟩
    · exact add_nonneg hA (by assumption)
    intro x n hn
    rw [poly, Polynomial.eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (h x n ((le_max_left _ _).trans hn)) (h' x n ((le_max_right _ _).trans hn)))
  · refine ⟨|a|, k, abs_nonneg _, Nat.cast_nonneg _, ?_⟩
    intro x n hn
    rw [poly, Polynomial.eval_monomial, abs_mul, ← exp_nat_mul, abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right hn (le_max_right _ _))

variable {μ : ℝ → Measure ℝ}

/-- Convergence on a test function, including eventual integrability. -/
def Test (μ : ℝ → Measure ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, Integrable f (μ t)) ∧ Integrable f U ∧
    Tendsto (fun t => ∫ x, f x ∂μ t) atTop (𝓝 (∫ x, f x ∂U))

theorem Test.add {f g : ℝ → ℝ} (hf : Test μ f) (hg : Test μ g) :
    Test μ (fun x => f x + g x) := by
  refine ⟨?_, hf.2.1.add hg.2.1, ?_⟩
  · filter_upwards [hf.1, hg.1] with t ht ht'
    exact ht.add ht'
  rw [integral_add hf.2.1 hg.2.1]
  apply (hf.2.2.add hg.2.2).congr'
  filter_upwards [hf.1, hg.1] with t ht ht'
  exact (integral_add ht ht').symm

theorem Test.mul {f : ℝ → ℝ} (hf : Test μ f) (a : ℝ) :
    Test μ (fun x => a * f x) := by
  refine ⟨hf.1.mono (fun _ h => h.const_mul a), hf.2.1.const_mul a, ?_⟩
  simp_rw [integral_const_mul]
  exact hf.2.2.const_mul a

theorem polynomial_test (h : ∀ d, Test μ (e d)) (p : ℝ[X]) : Test μ (poly p) := by
  refine p.induction_on' (fun a b ha hb => ?_) fun k a => ?_
  · have he : poly (a + b) = fun x => poly a x + poly b x := by
      funext x
      simp [poly]
    rw [he]
    exact ha.add hb
  · have eq : poly (Polynomial.monomial k a) = (fun x => a * e k x) := by
      funext x
      rw [poly, Polynomial.eval_monomial, ← exp_nat_mul, e, neg_mul, mul_neg]
    rw [eq]
    exact (h k).mul a

def tails (n x : ℝ) : ℝ := e n x + exp (-n) * e (-n) x

theorem tail_test (h : ∀ d, Test μ (e d)) (n : ℝ) : Test μ (tails n) :=
  (h n).add ((h (-n)).mul _)

theorem tail_bound (h : ∀ d, Test μ (e d)) {n : ℝ} (hn : 0 < n) :
    (∫ x, tails n x ∂U) ≤ 2 / n := by
  unfold tails
  rw [integral_add (h n).2.1 ((h (-n)).2.1.const_mul _), integral_const_mul,
    uniform_exp, uniform_exp, phi_nonzero hn.ne', phi_nonzero (neg_ne_zero.mpr hn.ne'), neg_neg]
  have eq : exp (-n) * exp n = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [← mul_div_assoc, mul_sub, eq, mul_one, div_neg, ← neg_div, neg_sub,
    ← add_div, div_le_div_iff_of_pos_right hn]
  linarith [exp_pos (-n)]

/-- A global envelope for polynomial approximation error. -/
theorem approximation {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ[X], ∃ C n : ℝ, 0 ≤ C ∧ 0 < n ∧ C * (2 / n) < ε ∧
      ∀ x : ℝ, |f x - poly p x| ≤ ε * e 0 x + C * tails n x := by
  have hc : ContinuousOn (fun y : ℝ => f (-log y)) (Icc (exp (-1)) 1) :=
    hf.comp_continuousOn (continuousOn_id.log
      (fun y hy => ((exp_pos _).trans_le hy.1).ne')).neg
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ hc ε he
  obtain ⟨C, d, hC, hd, hg⟩ := growth p
  let n := d + 2 * (B + C) / ε + 1
  have hB := (abs_nonneg _).trans (hb 0)
  have hn : 0 < n := by unfold n; positivity
  have hn' : d ≤ n := by
    unfold n
    have hq : 0 ≤ 2 * (B + C) / ε := by positivity
    linarith
  refine ⟨p, B + C, n, add_nonneg hB hC, hn, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ hn, mul_comm ε, ← div_lt_iff₀ he]
    unfold n
    rw [mul_comm (B + C) 2]
    linarith
  intro x
  have hpos : 0 ≤ tails n x := by unfold tails e; positivity
  have hzero : e 0 x = 1 := by simp [e]
  rw [hzero, mul_one]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hy : exp (-x) ∈ Icc (exp (-1)) 1 :=
      ⟨exp_le_exp.mpr (neg_le_neg hx.2), exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)⟩
    have hh := hp _ hy
    rw [log_exp, neg_neg, abs_sub_comm] at hh
    exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg hB hC) hpos))
  have hm : exp (n * max (-x) 0) ≤ tails n x := by
    unfold tails e
    rcases le_total x 0 with hx' | hx'
    · rw [max_eq_left (neg_nonneg.mpr hx'), mul_neg, neg_mul]
      exact le_add_of_nonneg_right (by positivity)
    · have hx'' : 1 ≤ x := le_of_not_gt (fun hlt => hx ⟨hx', hlt.le⟩)
      rw [max_eq_right (neg_nonpos.mpr hx'), mul_zero, exp_zero, ← exp_add, neg_neg]
      apply le_add_of_nonneg_of_le (exp_pos _).le
      exact one_le_exp_iff.mpr (by nlinarith)
  have h1 : 1 ≤ tails n x :=
    (one_le_exp_iff.mpr (mul_nonneg hn.le (le_max_right _ _))).trans hm
  apply le_add_of_nonneg_of_le he.le
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((hb x).trans (le_mul_of_one_le_right hB h1))
    ((hg x n hn').trans (mul_le_mul_of_nonneg_left hm hC)))

theorem interval_error {f g b : ℝ → ℝ} {ν : Measure ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hb : Integrable b ν)
    (h : ∀ x, |f x - g x| ≤ b x) :
    |(∫ x, f x ∂ν) - ∫ x, g x ∂ν| ≤ ∫ x, b x ∂ν := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs hb h)

/-- Convergence of all bounded continuous test integrals, with no common
support requirement on the input laws. -/
theorem weak_uniform (h : ∀ d, Test μ (e d))
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun t => ∫ x, f x ∂μ t) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  change Tendsto _ _ (𝓝 (∫ x, f x ∂U))
  have hi (ν : Measure ℝ) (he : Integrable (e 0) ν) : Integrable f ν := by
    apply (he.const_mul B).mono' hf.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa [e, Real.norm_eq_abs] using hb x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := ε / 6
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨p, C, n, hC, hn, hCn, ha⟩ := approximation hf hb hr
  let b := fun x => r * e 0 x + C * tails n x
  have hbt : Test μ b := ((h 0).mul r).add ((tail_test h n).mul C)
  have hpt := polynomial_test h p
  have hbu : (∫ x, b x ∂U) < 2 * r := by
    unfold b
    rw [integral_add ((h 0).2.1.const_mul _) ((tail_test h n).2.1.const_mul _),
      integral_const_mul, integral_const_mul, uniform_exp, phi_zero]
    linarith [mul_le_mul_of_nonneg_left (tail_bound h hn) hC]
  have hfu := interval_error (hi U (h 0).2.1) hpt.2.1 hbt.2.1 ha
  filter_upwards [(h 0).1, hpt.1, hbt.1, hbt.2.2.eventually (gt_mem_nhds hbu),
    (Metric.tendsto_nhds.mp hpt.2.2) r hr] with t hz hpt' hbt' hbl hp
  have hft := interval_error (hi (μ t) hz) hpt' hbt' ha
  rw [Real.dist_eq] at hp ⊢
  rw [abs_lt] at hp ⊢
  have h₁ := abs_le.mp hft
  have h₂ := abs_le.mp hfu
  constructor <;> linarith [show ε = 6 * r by unfold r; ring]

/-- Convenience form using the same transform and limiting integral
as the weighted-clock theorem. -/
theorem weak_from_laplace
    (hI : ∀ d : ℝ, ∀ᶠ t in atTop, Integrable (fun x => exp (-d * x)) (μ t))
    (h : ∀ d : ℝ, Tendsto (fun t => ∫ x, exp (-d * x) ∂μ t) atTop (𝓝 (phi d)))
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun t => ∫ x, f x ∂μ t) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  refine weak_uniform (fun d => ⟨hI d, ?_, ?_⟩) hf hb
  · have hc : Continuous (e d) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [uniform_exp]
    exact h d

/-- Apply the criterion when the family is represented by the weighted
clock. The Laplace integral identity states which laws are being tested. -/
theorem weighted_law {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {a A p m c : ℝ} (ha : 0 < a) (hA : 0 < A)
    {W : ℝ → Ω → ℝ} {D : ℝ → ℝ} (hw : ∀ᶠ ρ in atTop, ∀ᵐ ω ∂ν, 0 < W ρ ω)
    (hD : ∀ᶠ ρ in atTop, D ρ ≠ 0)
    {M g : ℝ → ℝ} (hM : Tendsto M (𝓝 0) (𝓝 1)) (hg : Tendsto g (𝓝 0) (𝓝 1))
    (h₀ : Tendsto (fun ρ => scaled ν W D p m ρ 0 - log (log ρ)) atTop (𝓝 c))
    (herr : ∀ δ : ℝ, δ ≠ 0 → Tendsto (fun ρ => scaled ν W D p m ρ (shift δ ρ) -
      g (shift δ ρ) * leading a (A * log ρ) M (shift δ ρ)) atTop (𝓝 0))
    (hI : ∀ d : ℝ, ∀ᶠ t in atTop, Integrable (fun x => exp (-d * x)) (μ t))
    (hlaw : ∀ d : ℝ, ∀ᶠ t in atTop, (∫ x, exp (-d * x) ∂μ t) = weightedLT ν W p m d t)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun t => ∫ x, f x ∂μ t) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  apply weak_from_laplace hI _ hf hb
  intro d
  apply (weighted_transform_limit ν ha hA hw hD hM hg h₀ herr d).congr'
  exact (hlaw d).mono fun _ he => he.symm

end

#print axioms growth
#print axioms tail_bound
#print axioms approximation
#print axioms weak_uniform
#print axioms weak_from_laplace
#print axioms weighted_law

end GaussianClocks.WindowLaw
