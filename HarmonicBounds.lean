import ClockCounts
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# The upper frequency bound in Theorem 8

The frequencies are consecutive indices between 0 and J, and any
coefficient may vanish. The zero count on an interval of length 2π/β
is a count of distinct points. This suffices for the simple profiles
in Theorem 8. The polynomial argument below does not require simplicity.
-/

open Set Filter Polynomial
open scoped Real ComplexConjugate

namespace GaussianClocks.HarmonicBounds

open Stability Crossings

noncomputable section

def point (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def profile (J : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (J + 1), c j * (point t)⁻¹ ^ j).re

/-- The real Fourier convention in (6.6). -/
theorem profile_eq (J : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    profile J c t = ∑ j ∈ Finset.range (J + 1),
      (c j * Complex.exp (-(j : ℂ) * ((t : ℂ) * Complex.I))).re := by
  unfold profile point
  simp only [Complex.re_sum, neg_mul, Complex.exp_neg, Complex.exp_nat_mul, inv_pow]

/-- Clear negative powers by multiplying twice the real part by z^J. -/
def cleared (J : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (J + 1),
    (C (c j) * X ^ (J - j) + C (conj (c j)) * X ^ (J + j))

theorem degree_bound (J : ℕ) (c : ℕ → ℂ) :
    (cleared J c).natDegree ≤ 2 * J := by
  unfold cleared
  apply natDegree_sum_le_of_forall_le
  intro j hj
  replace hj := Finset.mem_range.mp hj
  exact natDegree_add_le_of_degree_le
    ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
    ((natDegree_C_mul_X_pow_le _ _).trans (by omega))

theorem point_ne_zero (t : ℝ) : point t ≠ 0 := Complex.exp_ne_zero _

theorem conj_point (t : ℝ) : conj (point t) = (point t)⁻¹ := by
  unfold point
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

theorem eval_cleared (J : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (cleared J c).eval (point t) = point t ^ J * (2 * (profile J c t : ℂ)) := by
  have h := Complex.add_conj (∑ j ∈ Finset.range (J + 1), c j * (point t)⁻¹ ^ j)
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  unfold cleared profile
  rw [← h, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X,
    map_mul, map_pow, map_inv₀, conj_point, inv_inv, inv_pow,
    pow_sub₀ _ (point_ne_zero _) hj', pow_add]
  ring

theorem cleared_nonzero {J : ℕ} {c : ℕ → ℂ} {t : ℝ}
    (h : profile J c t ≠ 0) : cleared J c ≠ 0 := by
  have hn : (cleared J c).eval (point t) ≠ 0 := by
    rw [eval_cleared]
    exact mul_ne_zero (pow_ne_zero _ (point_ne_zero _))
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h))
  intro h0
  exact hn (by rw [h0, eval_zero])

/-- Shift the angles into the principal strip (-π,π] before taking logs. -/
theorem point_inj {a β : ℝ} (hβ : 0 < β) :
    InjOn (fun x => point (β * x)) (Ioc a (a + 2 * π / β)) := by
  have strip : ∀ x ∈ Ioc a (a + 2 * π / β),
      -π < β * x - (β * a + π) ∧ β * x - (β * a + π) ≤ π := by
    intro x hx
    have lo := mul_lt_mul_of_pos_left hx.1 hβ
    have hi := (le_div_iff₀ hβ).mp (show x - a ≤ 2 * π / β by linarith [hx.2])
    constructor <;> linarith
  intro x hx y hy h
  let arg (w : ℝ) := ((β * w - (β * a + π) : ℝ) : ℂ) * Complex.I
  have him (w : ℝ) : (arg w).im = β * w - (β * a + π) := by
    rw [show arg w = _ from rfl, Complex.mul_I_im, Complex.ofReal_re]
  have he : Complex.exp (arg x) = Complex.exp (arg y) := by
    change point (β * x) = point (β * y) at h
    unfold point at h
    simp only [arg, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h]
  have heq := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (show -π < (arg x).im by rw [him]; exact (strip x hx).1)
    (show (arg x).im ≤ π by rw [him]; exact (strip x hx).2)
    (show -π < (arg y).im by rw [him]; exact (strip y hy).1)
    (show (arg y).im ≤ π by rw [him]; exact (strip y hy).2) he
  have hxy := congrArg Complex.im heq
  rw [him, him] at hxy
  exact mul_left_cancel₀ hβ.ne' (sub_left_inj.mp hxy)

theorem roots_bound {J : ℕ} {c : ℕ → ℂ} {a β : ℝ} (hβ : 0 < β)
    (ha : profile J c (β * a) ≠ 0) :
    let Z := zeros (fun t => profile J c (β * t)) a (a + 2 * π / β)
    Z.Finite ∧ Z.ncard ≤ 2 * J := by
  classical
  let Z := zeros (fun t => profile J c (β * t)) a (a + 2 * π / β)
  let P := cleared J c
  let R : Set ℂ := P.roots.toFinset
  let z : ℝ → ℂ := fun t => point (β * t)
  have hi : InjOn z Z := by
    apply (point_inj hβ).mono
    intro x hx
    refine ⟨lt_of_le_of_ne hx.1.1 ?_, hx.1.2⟩
    intro h
    exact ha (h.symm ▸ hx.2)
  have hm : MapsTo z Z R := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (cleared_nonzero ha)).mpr
    change (cleared J c).eval (point (β * x)) = 0
    have h0 : profile J c (β * x) = 0 := hx.2
    rw [eval_cleared, h0, Complex.ofReal_zero, mul_zero, mul_zero]
  have hr : R.Finite := Finset.finite_toSet _
  refine ⟨Finite.of_finite_image (hr.subset (mapsTo'.mp hm)) hi, ?_⟩
  calc
    Z.ncard ≤ R.ncard := ncard_le_ncard_of_injOn z hm hi hr
    _ = P.roots.toFinset.card := ncard_coe_Finset _
    _ ≤ P.natDegree := card_le_degree_of_subset_roots (fun _ h => Multiset.mem_toFinset.mp h)
    _ ≤ 2 * J := degree_bound J c

theorem smooth_profile (J : ℕ) (c : ℕ → ℂ) (β : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => profile J c (β * t)) := by
  simp_rw [profile_eq]
  apply ContDiff.sum
  intro j _
  have hb : ContDiff ℝ 1 (fun t : ℝ => ((β * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact Complex.reCLM.contDiff.comp
    (contDiff_const.mul (contDiff_const.mul (hb.mul contDiff_const)).cexp)

theorem end_value (J : ℕ) (c : ℕ → ℂ) (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    profile J c (β * (a + 2 * π / β)) = profile J c (β * a) := by
  have hp : point (β * (a + 2 * π / β)) = point (β * a) := by
    unfold point
    rw [mul_add, mul_div_cancel₀ _ hβ.ne', Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [profile, hp]

def polarity (x : ℝ) : ℕ := if x < 0 then 1 else 0

private theorem unchanged {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    polarity (f a) = polarity (f b) := by
  have hno : (0 : ℝ) ∉ f '' Icc a b := by
    rintro ⟨x, hx, e⟩
    exact hne x hx e
  unfold polarity
  split_ifs with ha hb hb
  · rfl
  · exact (hno (intermediate_value_Icc hab hc ⟨ha.le, not_lt.mp hb⟩)).elim
  · exact (hno (intermediate_value_Icc' hab hc ⟨hb.le, not_lt.mp ha⟩)).elim
  · rfl

private theorem flipped {u v : ℝ} (h : Straddles u v) :
    polarity u + polarity v = 1 := by
  unfold polarity
  rcases h with h | h
  · rw [if_pos h.1, if_neg (not_lt.mpr h.2.le)]
  · rw [if_pos h.1, if_neg (not_lt.mpr h.2.le)]

/-- Moving across all simple interior zeros toggles the endpoint sign
once per zero. The leftmost zero is isolated with a derivative bracket. -/
theorem parity_aux {f : ℝ → ℝ} {a b : ℝ} (n : ℕ) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ContinuousOn (deriv f) (Icc a b))
    (hz : (zeros f a b).Finite) (hlen : (zeros f a b).ncard = n)
    (hs : ∀ x ∈ zeros f a b, x ∈ Ioo a b ∧ deriv f x ≠ 0) :
    (polarity (f a) + n) % 2 = polarity (f b) := by
  induction n generalizing a with
  | zero =>
    have hne : ∀ t ∈ Icc a b, f t ≠ 0 := by
      intro t ht e
      exact ncard_ne_zero_of_mem (show t ∈ zeros f a b from ⟨ht, e⟩) hz hlen
    rw [unchanged hab hc hne, Nat.add_zero]
    unfold polarity
    split <;> rfl
  | succ n ih =>
    have hn := (ncard_pos hz).mp (show 0 < (zeros f a b).ncard by omega)
    obtain ⟨x, hx, hmin⟩ := Set.exists_min_image (zeros f a b) id hz hn
    obtain ⟨hxi, hxd⟩ := hs x hx
    obtain ⟨l, r, hxr, hbox, hsgn, hnd⟩ := Stability.bracket hxi hx.2 hc
      (hd.continuousAt (Icc_mem_nhds hxi.1 hxi.2)) hxd
    have hlr := hxr.1.trans hxr.2
    have hl := hbox (show l ∈ Icc l r from ⟨le_rfl, hlr.le⟩)
    have hr := hbox (show r ∈ Icc l r from ⟨hlr.le, le_rfl⟩)
    have start : polarity (f a) = polarity (f l) := by
      apply unchanged hl.1.le (hc.mono (Icc_subset_Icc le_rfl hl.2.le))
      intro t ht e
      have hxt : x ≤ t := hmin t ⟨⟨ht.1, ht.2.trans hl.2.le⟩, e⟩
      exact (not_le.mpr hxr.1) (hxt.trans ht.2)
    have hdom : Icc r b ⊆ Icc a b := Icc_subset_Icc hr.1.le le_rfl
    have sub : zeros f r b ⊆ zeros f a b := fun _ ht => ⟨hdom ht.1, ht.2⟩
    have eq : zeros f r b = zeros f a b \ {x} := by
      ext t
      constructor
      · intro ht
        exact ⟨sub ht, show t ≠ x from (hxr.2.trans_le ht.1.1).ne'⟩
      · rintro ⟨ht, htne⟩
        refine ⟨⟨?_, ht.1.2⟩, ht.2⟩
        by_contra! hn
        have hxt : x ≤ t := hmin t ht
        have hlt : t ∈ Icc l r := ⟨hxr.1.le.trans hxt, hn.le⟩
        exact htne (Stability.overlap hc ht hx hlt ⟨hxr.1.le, hxr.2.le⟩
          hlt hlt hnd hnd)
    have hlens : (zeros f r b).ncard = n := by
      rw [eq, ncard_diff_singleton_of_mem hx hz, hlen, Nat.succ_sub_one]
    have hsr : ∀ t ∈ zeros f r b, t ∈ Ioo r b ∧ deriv f t ≠ 0 := by
      intro t ht
      have hi := hs t (sub ht)
      refine ⟨⟨lt_of_le_of_ne ht.1.1 ?_, hi.1.2⟩, hi.2⟩
      intro h
      have he : f r = 0 := h.symm ▸ ht.2
      rcases hsgn with h | h <;> linarith [h.2, h.1]
    have suffix := ih hr.2.le (hc.mono hdom) (hd.mono hdom) (hz.subset sub) hlens hsr
    have changeSign := flipped hsgn
    omega

theorem even_of_simple {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ContinuousOn (deriv f) (Icc a b))
    (hz : (zeros f a b).Finite)
    (hs : ∀ x ∈ zeros f a b, x ∈ Ioo a b ∧ deriv f x ≠ 0)
    (he : f b = f a) : (zeros f a b).ncard % 2 = 0 := by
  have h := parity_aux _ hab hc hd hz rfl hs
  rw [he] at h
  omega

/-- One period in log time, with a fixed phase at both endpoints. -/
def stop (a β : ℝ) := a + 2 * π / β

def traceFn (J : ℕ) (c : ℕ → ℂ) (β : ℝ) : ℝ → ℝ := fun t => profile J c (β * t)

/-- The zero list of a simple trigonometric profile. The stored order
of a simple zero is zero, following the convention in CrossingCounts. -/
def orders (J : ℕ) (c : ℕ → ℂ) (a β : ℝ) : List ℕ :=
  List.replicate (zeros (traceFn J c β) a (stop a β)).ncard 0

theorem orders_simple (J : ℕ) (c : ℕ → ℂ) (a β : ℝ) : simple (orders J c a β) := by
  intro m hm
  exact (List.mem_replicate.mp hm).2

theorem orders_variation (J : ℕ) (c : ℕ → ℂ) (a β : ℝ) :
    variation (orders J c a β) = (zeros (traceFn J c β) a (stop a β)).ncard := by
  rw [variation_of_simple _ (orders_simple J c a β), orders, List.length_replicate]

/-- The data external to this file for one simple limiting profile.
Finiteness, endpoint sign closure, the degree bound and regularity of
the limit are proved below. -/
structure Converges (J : ℕ) (c : ℕ → ℂ) (a β : ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  start : traceFn J c β a ≠ 0
  regular : ∀ x ∈ zeros (traceFn J c β) a (stop a β), deriv (traceFn J c β) x ≠ 0
  continuous : ∀ᶠ i in atTop, ContinuousOn (g i) (Icc a (stop a β))
  values : Approaches atTop g (traceFn J c β) (Icc a (stop a β))
  derivatives : Approaches atTop (fun i => deriv (g i)) (deriv (traceFn J c β))
    (Icc a (stop a β))

def makeProfile {a β : ℝ} {J : ℕ} {c : ℕ → ℂ} {g : ℕ → ℝ → ℝ} (hβ : 0 < β)
    (h : Converges J c a β g) : Profile a (stop a β) g (orders J c a β) := by
  let f := traceFn J c β
  have hc : ContDiff ℝ 1 f := smooth_profile _ _ _
  have hd := hc.continuous_deriv le_rfl
  have hf : (zeros f a (stop a β)).Finite := (roots_bound hβ h.start).1
  have he : f (stop a β) = f a := end_value _ _ _ hβ
  have h0 : f a ≠ 0 := h.start
  have hs : ∀ x ∈ zeros f a (stop a β), x ∈ Ioo a (stop a β) ∧ deriv f x ≠ 0 := by
    intro x hx
    refine ⟨⟨lt_of_le_of_ne hx.1.1 ?_, lt_of_le_of_ne hx.1.2 ?_⟩, h.regular _ hx⟩
    · intro hi
      exact h0 (hi.symm ▸ hx.2)
    · intro hi
      exact h0 (he.symm.trans ((congrArg f hi).symm.trans hx.2))
  refine ⟨f, hc.continuous.continuousOn, hd.continuousOn, hf, hs,
    (List.length_replicate ..).symm, orders_simple _ _ _ _, ?_,
    h.continuous, h.values, h.derivatives⟩
  have hab : a ≤ stop a β :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hβ.le)
  have hmod := even_of_simple hab hc.continuous.continuousOn hd.continuousOn hf hs he
  have hpar := sign_parity (orders J c a β) true
  rw [orders_variation, bit] at hpar
  change (zeros (traceFn J c β) a (stop a β)).ncard % 2 = 0 at hmod
  cases hh : across (orders J c a β) true
  · rw [hh, bit] at hpar
    omega
  · rfl

/-- Starting with the actual zero list of the flux polynomial, append
the lists for the higher gamma parameters. -/
def chain (initial : List ℕ) (later : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => initial
  | n + 1 => later n

/-- Necessary counts in Theorem 8. The Sturm–Hurwitz lower bound and
the local and global properties of gamma smoothing remain hypotheses.
The upper bound, finiteness, parity and count transfer are conclusions. -/
theorem harmonic_band_counts {a β : ℝ} {k J : ℕ} {F M : ℕ → ℝ → ℝ}
    {cF cM : ℕ → ℂ} (hβ : 0 < β)
    (hF : Converges J cF a β F) (hM : Converges J cM a β M)
    (later : ℕ → List ℕ)
    (step : ∀ h, Step (chain (orders J cF a β) later h) (later h))
    (diminish : ∀ h, variation (later h) ≤ (zeros (traceFn J cM β) a (stop a β)).ncard)
    (low : 2 * k ≤ (zeros (traceFn J cF β) a (stop a β)).ncard) :
    ∃ r n : ℕ, k ≤ r ∧ r ≤ n ∧ n ≤ J ∧
      ∀ᶠ i in atTop, HasCount a (stop a β) (F i) (2 * r) ∧
        HasCount a (stop a β) (M i) (2 * n) := by
  refine eventual_band_counts (orders J cM a β) (chain (orders J cF a β) later) k J
    (makeProfile hβ hF) (makeProfile hβ hM) step ?_ ?_ ?_
  · intro h
    rw [orders_variation]
    exact diminish h
  · rw [chain, orders_variation]
    exact low
  · have hle := (total_le_length_iff _).mpr (orders_simple J cM a β)
    refine hle.trans ?_
    rw [orders, List.length_replicate]
    exact (roots_bound hβ hM.start).2

end

#print axioms profile_eq
#print axioms degree_bound
#print axioms eval_cleared
#print axioms point_inj
#print axioms roots_bound
#print axioms smooth_profile
#print axioms end_value
#print axioms even_of_simple
#print axioms makeProfile
#print axioms harmonic_band_counts

end GaussianClocks.HarmonicBounds
