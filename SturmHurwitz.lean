import HarmonicBounds
import Mathlib.Algebra.GeomSum

/-!
# A discrete Sturm–Hurwitz argument for simple real trigonometric profiles

Use a finite equally spaced grid anchored at the nonzero left endpoint.
The product of the sines of half the distances to the roots changes sign
exactly where the profile does. Too few roots would force an identically
zero sum on this grid by geometric summation, contradicting the signs.
-/

open Set Filter
open scoped Real

namespace GaussianClocks.HarmonicBounds

open Stability Crossings

noncomputable section

private def grid (a β : ℝ) (N i : ℕ) := a + i * (2 * π / N) / β

private theorem grid_mem {a β : ℝ} {i N : ℕ} (hi : i < N) (hβ : 0 < β) :
    grid a β N i ∈ Icc a (stop a β) := by
  have hi' : (i : ℝ) < N := by exact_mod_cast hi
  have hN : 0 < (N : ℝ) := (Nat.cast_nonneg i).trans_lt hi'
  have hp := div_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos) hN
  have hle := mul_le_mul_of_nonneg_right hi'.le hp.le
  rw [mul_div_cancel₀ _ hN.ne'] at hle
  exact ⟨le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (Nat.cast_nonneg i) hp.le) hβ.le),
    add_le_add_left (div_le_div_of_nonneg_right hle hβ.le) _⟩

private theorem point_add (x y : ℝ) : point (x + y) = point x * point y := by
  simp only [point, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem point_neg (x : ℝ) : point (-x) = (point x)⁻¹ := by
  simp only [point, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private theorem point_pow (x : ℝ) (n : ℕ) : point x ^ n = point (n * x) := by
  unfold point
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem point_period : point (2 * π) = 1 := by
  unfold point
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]

private theorem geometric_vanish {n N : ℕ} (hn : 0 < n) (h : n < N) :
    ∑ i ∈ Finset.range N, (point (n * (2 * π / N)))⁻¹ ^ i = 0 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h' : (n : ℝ) < N := by exact_mod_cast h
  have hN := hn'.trans h'
  have hp := div_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos) hN
  have hlt := mul_lt_mul_of_pos_right h' hp
  rw [mul_div_cancel₀ _ hN.ne'] at hlt
  have hne : point (n * (2 * π / N)) ≠ 1 := by
    intro h1
    have e := point_inj (a := 0) (β := 1) zero_lt_one
    have hx : (n : ℝ) * (2 * π / N) ∈ Ioc 0 (0 + 2 * π / (1 : ℝ)) :=
      ⟨mul_pos hn' hp, by simpa using hlt.le⟩
    have hy : 2 * π ∈ Ioc 0 (0 + 2 * π / (1 : ℝ)) :=
      ⟨by linarith [Real.pi_pos], by simp⟩
    exact hlt.ne (e hx hy (by simpa only [one_mul] using h1.trans point_period.symm))
  have hz : point (n * (2 * π / N)) ^ N = 1 := by
    rw [point_pow, mul_left_comm, mul_div_cancel₀ _ hN.ne', ← point_pow, point_period, one_pow]
  have ge := geom_sum_mul (point (n * (2 * π / N)))⁻¹ N
  rw [inv_pow, hz, inv_one, sub_self] at ge
  exact (mul_eq_zero.mp ge).resolve_right (sub_ne_zero.mpr (inv_ne_one.mpr hne))

private def wave (β t : ℝ) := point (-(β * t / 2))

private theorem wave_square (β t : ℝ) : wave β t ^ 2 = (point (β * t))⁻¹ := by
  unfold wave
  rw [point_pow, show (2 : ℕ) * (-(β * t / 2)) = -(β * t) by push_cast; ring, point_neg]

private theorem wave_sum {n N : ℕ} (a : ℝ) {β : ℝ} (hβ : 0 < β)
    (hn : 0 < n) (h : n < N) :
    ∑ i ∈ Finset.range N, wave β (grid a β N i) ^ (2 * n) = 0 := by
  have e (i : ℕ) : wave β (grid a β N i) ^ (2 * n) =
      ((point (β * a))⁻¹ ^ n) * (point (n * (2 * π / N)))⁻¹ ^ i := by
    rw [pow_mul, wave_square, grid, mul_add, mul_div_cancel₀ _ hβ.ne',
      point_add, mul_inv, mul_pow, inv_pow (point (i * (2 * π / N))),
      inv_pow (point (n * (2 * π / N))), point_pow, point_pow, mul_left_comm]
  simp_rw [e]
  rw [← Finset.mul_sum, geometric_vanish hn h, mul_zero]

private def kernel (β x t : ℝ) := Real.sin (β * (x - t) / 2)
private def test (β : ℝ) (s : Finset ℝ) (t : ℝ) := ∏ x ∈ s, kernel β x t

private theorem split_kernel (β x t : ℝ) :
    (kernel β x t : ℂ) =
      (wave β x * (wave β t)⁻¹ - (wave β x)⁻¹ * wave β t) * Complex.I / 2 := by
  rw [kernel, Complex.ofReal_sin, Complex.sin]
  have hx : -((β * (x - t) / 2 : ℝ) : ℂ) * Complex.I =
      ((-(β * x / 2) : ℝ) : ℂ) * Complex.I - ((-(β * t / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have ht : ((β * (x - t) / 2 : ℝ) : ℂ) * Complex.I =
      ((-(β * t / 2) : ℝ) : ℂ) * Complex.I - ((-(β * x / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hx, ht, Complex.exp_sub, Complex.exp_sub]
  unfold wave point
  ring

private theorem split_step {d : ℕ} (hd : 0 < d) (β x : ℝ) (s : Finset ℝ)
    (hx : x ∉ s) (t : ℝ) :
    wave β t ^ d * (test β (insert x s) t : ℂ) =
      (wave β x * Complex.I / 2) * (wave β t ^ (d-1) * (test β s t : ℂ)) -
      ((wave β x)⁻¹ * Complex.I / 2) * (wave β t ^ (d+1) * (test β s t : ℂ)) := by
  have eq : test β (insert x s) t = kernel β x t * test β s t := Finset.prod_insert hx
  have hne : wave β t ≠ 0 := point_ne_zero _
  rw [eq, Complex.ofReal_mul, split_kernel, pow_sub₀ _ hne hd, pow_one, pow_succ]
  ring

/-- An even number of half-frequency sine factors preserves integer
frequencies. Under the two strict degree inequalities no frequency can
become zero or a multiple of the grid size. -/
private theorem test_sum (a : ℝ) {β : ℝ} (hβ : 0 < β) (s : Finset ℝ)
    (d N : ℕ) (lo : s.card < d) (hi : d + s.card < 2 * N)
    (even : (d + s.card) % 2 = 0) :
    ∑ i ∈ Finset.range N,
      wave β (grid a β N i) ^ d * (test β s (grid a β N i) : ℂ) = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.card_empty] at lo hi even
    have e : d = 2 * (d / 2) := by omega
    simp only [test, Finset.prod_empty, Complex.ofReal_one, mul_one]
    conv_lhs => arg 2; ext i; rw [e]
    exact wave_sum a hβ (by omega) (by omega)
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_not_mem hx] at lo hi even
    simp_rw [split_step (show 0 < d by omega) β x s hx]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ih (d-1) (by omega) (by omega) (by omega), ih (d+1) (by omega) (by omega) (by omega)]
    ring

private theorem orthogonality {k J N : ℕ} {c : ℕ → ℂ} (a : ℝ) {β : ℝ} (hβ : 0 < β)
    (s : Finset ℝ) (hc : ∀ j < k, c j = 0)
    (lo : s.card < 2 * k) (hi : 2 * J + s.card < 2 * N) (even : s.card % 2 = 0) :
    ∑ i ∈ Finset.range N,
      traceFn J c β (grid a β N i) * test β s (grid a β N i) = 0 := by
  let t := grid a β N
  let A := fun i j => c j * (point (β * t i))⁻¹ ^ j * (test β s (t i) : ℂ)
  have vanish : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (J + 1), A i j = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    replace hj := Finset.mem_range.mp hj
    by_cases h : j < k
    · simp [A, hc _ h]
    · have hp := test_sum a hβ s (2*j) N (by omega) (by omega) (by omega)
      simp only [A, ← wave_square, ← pow_mul, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ i ∈ Finset.range N,
        wave β (t i) ^ (2*j) * (test β s (t i) : ℂ)) = 0 from hp, mul_zero]
  have hr := congrArg Complex.re vanish
  simpa only [A, t, ← Finset.sum_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re,
    traceFn, profile] using hr

private theorem sign_mul {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    polarity (u*v) = (polarity u + polarity v) % 2 := by
  unfold polarity
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · rw [if_neg (not_lt.mpr (mul_pos_of_neg_of_neg hu hv).le), if_pos hu, if_pos hv]
  · rw [if_pos (mul_neg_of_neg_of_pos hu hv), if_pos hu, if_neg (not_lt.mpr hv.le)]
  · rw [if_pos (mul_neg_of_pos_of_neg hu hv), if_neg (not_lt.mpr hu.le), if_pos hv]
  · rw [if_neg (not_lt.mpr (mul_pos hu hv).le), if_neg (not_lt.mpr hu.le),
      if_neg (not_lt.mpr hv.le)]

private theorem test_sign {a β t : ℝ} (hβ : 0 < β) (ht : t ∈ Icc a (stop a β))
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Ioo a (stop a β)) (hne : t ∉ s) :
    test β s t ≠ 0 ∧ polarity (test β s t) = (s.filter (· < t)).card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp [test, polarity]
  | @insert x s hx ih =>
    have h0 : x ∈ Ioo a (stop a β) := hs x (Finset.mem_insert_self _ _)
    have hxt : x ≠ t := fun e => hne (e ▸ Finset.mem_insert_self _ _)
    have hn : t ∉ s := fun e => hne (Finset.mem_insert_of_mem e)
    obtain ⟨h1, h2⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy)) hn
    have hv := (lt_div_iff₀ hβ).mp (show x - t < 2 * π / β from by
      unfold stop at h0; linarith [ht.1, h0.2])
    have hw := (lt_div_iff₀ hβ).mp (show t - x < 2 * π / β from by
      unfold stop at ht; linarith [ht.2, h0.1])
    rw [show test β (insert x s) t = kernel β x t * test β s t from Finset.prod_insert hx]
    rcases lt_or_gt_of_ne hxt with h | h
    · have hk : kernel β x t < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ (sub_neg.mpr h)) (by norm_num))
        (by linarith)
      have hnf : x ∉ s.filter (· < t) := by simp [hx]
      refine ⟨mul_ne_zero hk.ne h1, ?_⟩
      rw [sign_mul hk.ne h1, h2, show polarity (kernel β x t) = 1 from if_pos hk,
        Finset.filter_insert, if_pos h, Finset.card_insert_of_not_mem hnf]
      omega
    · have hk : 0 < kernel β x t := Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos hβ (sub_pos.mpr h)) (by norm_num)) (by linarith)
      refine ⟨mul_ne_zero hk.ne' h1, ?_⟩
      rw [sign_mul hk.ne' h1, h2,
        show polarity (kernel β x t) = 0 from if_neg (not_lt.mpr hk.le),
        Finset.filter_insert, if_neg (not_lt.mpr h.le)]
      omega

private theorem signed_test {a β t : ℝ} {f : ℝ → ℝ} (s : Finset ℝ)
    (hβ : 0 < β) (ht : t ∈ Icc a (stop a β)) (hf : f t ≠ 0) (ha : f a ≠ 0)
    (hset : zeros f a (stop a β) = (s : Set ℝ))
    (hc : Continuous f) (hd : Continuous (deriv f))
    (hs : ∀ x ∈ zeros f a (stop a β), x ∈ Ioo a (stop a β) ∧ deriv f x ≠ 0) :
    0 < f a * (f t * test β s t) := by
  have hm (x : ℝ) : x ∈ s ↔ x ∈ zeros f a (stop a β) := by rw [hset]; rfl
  have hn : t ∉ s := fun h => hf ((hm t).mp h).2
  have hi : ∀ x ∈ s, x ∈ Ioo a (stop a β) := fun x hx => (hs x ((hm x).mp hx)).1
  obtain ⟨hne, hp⟩ := test_sign hβ ht s hi hn
  have sub : zeros f a t ⊆ zeros f a (stop a β) :=
    fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans ht.2⟩, hx.2⟩
  have hsmall : ∀ x ∈ zeros f a t, x ∈ Ioo a t ∧ deriv f x ≠ 0 := by
    intro x hx
    have hh := hs x (sub hx)
    exact ⟨⟨hh.1.1, lt_of_le_of_ne hx.1.2 (fun h => hf (h ▸ hx.2))⟩, hh.2⟩
  have eq : zeros f a t = (↑(s.filter (· < t)) : Set ℝ) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, hm]
    exact ⟨fun hx => ⟨sub hx, (hsmall x hx).1.2⟩,
      fun h => ⟨⟨h.1.1.1, h.2.le⟩, h.1.2⟩⟩
  have hz : (zeros f a t).Finite := by rw [eq]; exact Finset.finite_toSet _
  have hcard : (zeros f a t).ncard = (s.filter (· < t)).card := by
    rw [eq, ncard_coe_Finset]
  have hpar := parity_aux _ ht.1 hc.continuousOn hd.continuousOn hz hcard hsmall
  have hz' : polarity (f a * (f t * test β s t)) = 0 := by
    rw [sign_mul ha (mul_ne_zero hf hne), sign_mul hf hne, hp]
    omega
  refine lt_of_le_of_ne (not_lt.mp ?_) (mul_ne_zero ha (mul_ne_zero hf hne)).symm
  intro hneg
  unfold polarity at hz'
  rw [if_pos hneg] at hz'
  contradiction

/-- Sturm–Hurwitz lower bound on distinct zeros, for a finite real
trigonometric polynomial with simple roots and a nonzero initial phase.
Only the low-frequency coefficient condition is needed. -/
theorem sturm_hurwitz {k J : ℕ} {c : ℕ → ℂ} {a β : ℝ} (hβ : 0 < β)
    (hmodes : ∀ j < k, c j = 0) (ha : traceFn J c β a ≠ 0)
    (regular : ∀ x ∈ zeros (traceFn J c β) a (stop a β), deriv (traceFn J c β) x ≠ 0) :
    2 * k ≤ (zeros (traceFn J c β) a (stop a β)).ncard := by
  classical
  let f := traceFn J c β
  have hc : ContDiff ℝ 1 f := smooth_profile _ _ _
  have he : f (stop a β) = f a := end_value _ _ _ hβ
  have hz : (zeros f a (stop a β)).Finite := (roots_bound hβ ha).1
  have hs : ∀ x ∈ zeros f a (stop a β), x ∈ Ioo a (stop a β) ∧ deriv f x ≠ 0 := by
    intro x hx
    refine ⟨⟨lt_of_le_of_ne hx.1.1 ?_, lt_of_le_of_ne hx.1.2 ?_⟩, regular _ hx⟩
    · intro hi
      exact ha (hi.symm ▸ hx.2)
    · intro hi
      exact ha (he.symm.trans ((congrArg f hi).symm.trans hx.2))
  have hab : a ≤ stop a β :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hβ.le)
  have hd := hc.continuous_deriv le_rfl
  have even := even_of_simple hab hc.continuous.continuousOn hd.continuousOn hz hs he
  let s := hz.toFinset
  have hset : zeros f a (stop a β) = (s : Set ℝ) := by simp [s]
  have hcard : (zeros f a (stop a β)).ncard = s.card := by rw [hset, ncard_coe_Finset]
  rw [hcard] at even
  change 2 * k ≤ (zeros f a (stop a β)).ncard
  rw [hcard]
  by_contra! hlo
  let N := J + s.card + 1
  have hN : 0 < N := by unfold N; omega
  have hsize : 2 * J + s.card < 2 * N := by unfold N; omega
  let t := grid a β N
  let term := fun i => f a * (f (t i) * test β s (t i))
  have zero : ∑ i ∈ Finset.range N, term i = 0 := by
    unfold term
    rw [← Finset.mul_sum, show (∑ i ∈ Finset.range N, f (t i) * test β s (t i)) = 0 from
      orthogonality a hβ s hmodes hlo hsize even, mul_zero]
  have pos : 0 < term 0 := by
    have ht : t 0 = a := by simp [t, grid]
    unfold term
    rw [ht]
    exact signed_test s hβ ⟨le_rfl, hab⟩ ha ha hset hc.continuous hd hs
  have nonneg : ∀ i ∈ Finset.range N, 0 ≤ term i := by
    intro i hi
    by_cases hf : f (t i) = 0
    · simp [term, hf]
    · exact (signed_test s hβ (grid_mem (Finset.mem_range.mp hi) hβ)
        hf ha hset hc.continuous hd hs).le
  have le := Finset.single_le_sum nonneg (Finset.mem_range.mpr hN)
  exact (not_le_of_gt pos) (le.trans_eq zero)

/-- The necessary fixed-band counts, with the lower and upper frequency
bounds both proved from concrete trigonometric polynomials. The remaining
inputs are the two profile limits and the gamma smoothing properties. -/
theorem fourier_band_counts {a β : ℝ} {k J : ℕ} {F M : ℕ → ℝ → ℝ}
    {cF cM : ℕ → ℂ} (hβ : 0 < β) (hmodes : ∀ j < k, cF j = 0)
    (hF : Converges J cF a β F) (hM : Converges J cM a β M)
    (later : ℕ → List ℕ)
    (step : ∀ h, Step (chain (orders J cF a β) later h) (later h))
    (diminish : ∀ h, variation (later h) ≤ (zeros (traceFn J cM β) a (stop a β)).ncard) :
    ∃ r n : ℕ, k ≤ r ∧ r ≤ n ∧ n ≤ J ∧
      ∀ᶠ i in atTop, HasCount a (stop a β) (F i) (2 * r) ∧
        HasCount a (stop a β) (M i) (2 * n) := by
  exact harmonic_band_counts hβ hF hM later step diminish
    (sturm_hurwitz hβ hmodes hF.start hF.regular)

end

#print axioms sturm_hurwitz
#print axioms fourier_band_counts

end GaussianClocks.HarmonicBounds
