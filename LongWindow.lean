import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-window integral tests for Lemma 1

For finite rank the determinant is the actual product of the input
eigenvalue functions. A large-time lower bound on their product is
assumed. No probabilistic representation or spectral theorem is assumed
inside the scalar integration lemmas.
-/

open Set MeasureTheory Filter

namespace GaussianClocks.LongWindow

noncomputable section

/-- A two-sided comparison at infinity reduces the tail to one power. -/
theorem tail_iff {f : ℝ → ℝ} {b L U : ℝ} (hm : Measurable f)
    (hL : 0 < L) (bounds : ∀ t : ℝ, 1 ≤ t → L * t ^ b ≤ f t ∧ f t ≤ U * t ^ b) :
    IntegrableOn f (Ioi 1) ↔ b < -1 := by
  rw [← integrableOn_Ioi_rpow_iff (s := b) (t := 1) zero_lt_one]
  constructor
  · intro h
    refine (Integrable.const_mul h L⁻¹).mono'
      (measurable_id.pow_const b).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := zero_lt_one.trans (show 1 < t from ht)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le b), le_inv_mul_iff₀ hL]
    exact (bounds t (le_of_lt ht)).1
  · intro h
    refine (Integrable.const_mul h U).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := zero_lt_one.trans (show 1 < t from ht)
    have e := bounds t (le_of_lt ht)
    rw [Real.norm_of_nonneg ((mul_nonneg hL.le (Real.rpow_nonneg hp.le b)).trans e.1)]
    exact e.2

/-- A bounded nonnegative window factor costs no integrability at zero. -/
theorem small_integrable {p : ℝ} {L : ℝ → ℝ} (hp : 0 < p) (hm : Measurable L)
    (hL : ∀ t : ℝ, 0 < t → 0 ≤ L t ∧ L t ≤ 1) :
    IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * L t) (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (s := p - 1) (t := 1) zero_lt_one).mpr (by linarith)
  refine (Integrable.const_mul h p).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have e := hL t ht.1
  have ht0 := mul_nonneg hp.le (Real.rpow_nonneg ht.1.le (p - 1))
  rw [Real.norm_of_nonneg (mul_nonneg ht0 e.1)]
  exact mul_le_of_le_one_right ht0 e.2

/-- Also applies to a strict threshold probability, once corresponding
two-sided scalar estimates have been obtained. -/
theorem window_iff {p q L U : ℝ} {w : ℝ → ℝ} (hp : 0 < p)
    (hm : Measurable w) (hw : ∀ t : ℝ, 0 < t → 0 ≤ w t ∧ w t ≤ 1)
    (hL : 0 < L) (bounds : ∀ t : ℝ, 1 ≤ t → L * t ^ (-q) ≤ w t ∧ w t ≤ U * t ^ (-q)) :
    IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * w t) (Ioi 0) ↔ p < q := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union,
    and_iff_right (small_integrable hp hm hw)]
  have H : ∀ t : ℝ, 1 ≤ t →
      (p * L) * t ^ (p - 1 + -q) ≤ p * t ^ (p - 1) * w t ∧
      p * t ^ (p - 1) * w t ≤ (p * U) * t ^ (p - 1 + -q) := by
    intro t ht
    have ht0 := zero_lt_one.trans_le ht
    have e := bounds t ht
    have hpos := mul_nonneg hp.le (Real.rpow_nonneg ht0.le (p - 1))
    rw [Real.rpow_add ht0]
    constructor
    · convert mul_le_mul_of_nonneg_left e.1 hpos using 1
      ring
    · convert mul_le_mul_of_nonneg_left e.2 hpos using 1
      ring
  rw [tail_iff (by fun_prop) (mul_pos hp hL) H]
  constructor <;> intro h <;> linarith

def determinant {N : ℕ} (s : ℝ) (e : Fin N → ℝ → ℝ) (t : ℝ) :=
  ∏ i, (1 + s * e i t)

/-- No independence or asymptotic limit of individual eigenvalues is
needed. The upper bound is a consequence of e_i(t) ≤ t. -/
theorem determinant_bounds {N : ℕ} {s t c : ℝ} {e : Fin N → ℝ → ℝ}
    (hs : 0 < s) (ht : 1 ≤ t) (he : ∀ i, 0 ≤ e i t ∧ e i t ≤ t)
    (hc : c * t ^ N ≤ ∏ i, e i t) :
    (s ^ N * c) * t ^ N ≤ determinant s e t ∧
    determinant s e t ≤ (1 + s) ^ N * t ^ N := by
  constructor
  · calc
      _ = s ^ N * (c * t ^ N) := mul_assoc _ _ _
      _ ≤ s ^ N * ∏ i, e i t := mul_le_mul_of_nonneg_left hc (pow_nonneg hs.le _)
      _ = ∏ i, s * e i t := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ _ := Finset.prod_le_prod (fun i _ => mul_nonneg hs.le (he i).1)
        (fun i _ => le_add_of_nonneg_left zero_le_one)
  · calc
      _ ≤ ∏ _i : Fin N, (1 + s) * t := by
        apply Finset.prod_le_prod
        · exact fun i _ => add_nonneg zero_le_one (mul_nonneg hs.le (he i).1)
        · intro i _
          rw [add_mul, one_mul]
          exact add_le_add ht (mul_le_mul_of_nonneg_left (he i).2 hs.le)
      _ = _ := by simp [mul_pow]

private theorem convert_power {t u α : ℝ} (ht : 0 < t) (hu : 0 < u) (N : ℕ) :
    (u * t ^ N) ^ (-α) = u ^ (-α) * t ^ (-(α * N)) := by
  rw [Real.mul_rpow hu.le (pow_nonneg ht.le _), ← Real.rpow_natCast_mul ht.le]
  congr 2
  ring

theorem inverse_bounds {D t α L U : ℝ} {N : ℕ} (ht : 0 < t) (ha : 0 < α)
    (hL : 0 < L) (hU : 0 < U) (h : L * t ^ N ≤ D ∧ D ≤ U * t ^ N) :
    U ^ (-α) * t ^ (-(α * N)) ≤ D ^ (-α) ∧
    D ^ (-α) ≤ L ^ (-α) * t ^ (-(α * N)) := by
  rw [← convert_power ht hU, ← convert_power ht hL]
  have hpos := mul_pos hL (pow_pos ht N)
  exact ⟨Real.rpow_le_rpow_of_nonpos (hpos.trans_le h.1) h.2 (neg_nonpos.mpr ha.le),
    Real.rpow_le_rpow_of_nonpos hpos h.1 (neg_nonpos.mpr ha.le)⟩

/-- Spectral inputs at finite rank. The product lower bound is the
long-window estimate on the top Fredholm minor in (2.5). -/
structure Spectrum {N : ℕ} (e : Fin N → ℝ → ℝ) (c : ℝ) : Prop where
  meas : ∀ i, Measurable (e i)
  size : ∀ t, 0 < t → ∀ i, 0 ≤ e i t ∧ e i t ≤ t
  pos : 0 < c
  minor : ∀ t : ℝ, 1 ≤ t → c * t ^ N ≤ ∏ i, e i t

variable {N : ℕ} {e : Fin N → ℝ → ℝ} {s α p c : ℝ}

theorem Spectrum.measurable (h : Spectrum e c) (s α : ℝ) :
    Measurable (fun t => determinant s e t ^ (-α)) := by
  have hdet : Measurable (determinant s e) :=
    Finset.measurable_prod (f := fun i t => 1 + s * e i t) Finset.univ
      (fun i _ => measurable_const.add (measurable_const.mul (h.meas i)))
  exact hdet.pow_const _

theorem Spectrum.unit_bound (h : Spectrum e c) (hs : 0 < s) (ha : 0 < α)
    (t : ℝ) (ht : 0 < t) :
    0 ≤ determinant s e t ^ (-α) ∧ determinant s e t ^ (-α) ≤ 1 := by
  have hdet : 1 ≤ determinant s e t := by
    calc
      (1 : ℝ) = ∏ _i : Fin N, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ determinant s e t := Finset.prod_le_prod (fun _ _ => zero_le_one)
        (fun i _ => le_add_of_nonneg_right (mul_nonneg hs.le (h.size t ht i).1))
  exact ⟨Real.rpow_nonneg (zero_le_one.trans hdet) _,
    Real.rpow_le_one_of_one_le_of_nonpos hdet (neg_nonpos.mpr ha.le)⟩

theorem Spectrum.bounds (h : Spectrum e c) (hs : 0 < s) (ha : 0 < α)
    (t : ℝ) (ht : 1 ≤ t) :
    ((1+s) ^ N) ^ (-α) * t ^ (-(α * N)) ≤ determinant s e t ^ (-α) ∧
    determinant s e t ^ (-α) ≤ (s ^ N * c) ^ (-α) * t ^ (-(α * N)) := by
  have hp := zero_lt_one.trans_le ht
  exact inverse_bounds hp ha (mul_pos (pow_pos hs N) h.pos)
    (pow_pos (add_pos zero_lt_one hs) N)
    (determinant_bounds hs ht (h.size t hp) (h.minor t ht))

/-- The full uncapped flux integral, including short windows. -/
theorem finite_rank_iff (h : Spectrum e c) (hs : 0 < s) (ha : 0 < α) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * determinant s e t ^ (-α))
      (Ioi 0) ↔ p < α * N :=
  window_iff hp (h.measurable s α) (h.unit_bound hs ha)
    (Real.rpow_pos_of_pos (pow_pos (add_pos zero_lt_one hs) N) _) (h.bounds hs ha)

/-- At the critical order the two constants multiply log T. -/
theorem critical_log {q L U T : ℝ} {w : ℝ → ℝ} (hq : 0 < q)
    (hm : Measurable w) (hL : 0 < L) (hT : 1 ≤ T)
    (bounds : ∀ t : ℝ, 1 ≤ t → L * t ^ (-q) ≤ w t ∧ w t ≤ U * t ^ (-q)) :
    q * L * Real.log T ≤ (∫ t in (1 : ℝ)..T, q * t ^ (q-1) * w t) ∧
    (∫ t in (1 : ℝ)..T, q * t ^ (q-1) * w t) ≤ q * U * Real.log T := by
  let f (t : ℝ) := q * t ^ (q-1) * w t
  have compare (t : ℝ) (ht : 1 ≤ t) :
      q * L * t⁻¹ ≤ f t ∧ f t ≤ q * U * t⁻¹ := by
    have ht0 := zero_lt_one.trans_le ht
    have e := bounds t ht
    have hpos := mul_nonneg hq.le (Real.rpow_nonneg ht0.le (q-1))
    have eq : t ^ (q-1) * t ^ (-q) = t⁻¹ := by
      rw [← Real.rpow_add ht0, show q-1 + -q = -1 by ring, Real.rpow_neg_one]
    unfold f
    rw [← eq]
    constructor
    · convert mul_le_mul_of_nonneg_left e.1 hpos using 1
      ring
    · convert mul_le_mul_of_nonneg_left e.2 hpos using 1
      ring
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 1 T) :=
    continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans_le ht.1).ne')
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hcont.integrableOn_Icc
  have hlo := hi.const_mul (q * L)
  have hhi := hi.const_mul (q * U)
  have hf : IntervalIntegrable f volume 1 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hhi ⊢
    refine Integrable.mono' hhi (by unfold f; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have e := compare t ht.1
    have hp := mul_pos (mul_pos hq hL) (inv_pos.mpr (zero_lt_one.trans_le ht.1))
    rw [Real.norm_of_nonneg (hp.le.trans e.1)]
    exact e.2
  have lower := intervalIntegral.integral_mono_on hT hlo hf (fun x hx => (compare x hx.1).1)
  have upper := intervalIntegral.integral_mono_on hT hf hhi (fun x hx => (compare x hx.1).2)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one
    (zero_lt_one.trans_le hT), div_one] at lower upper
  exact ⟨lower, upper⟩

theorem finite_rank_critical_log (h : Spectrum e c) (hs : 0 < s)
    (ha : 0 < α) (hN : 0 < N) {T : ℝ} (hT : 1 ≤ T) :
    let q := α * (N : ℝ)
    let I := ∫ t in (1 : ℝ)..T, q * t ^ (q-1) * determinant s e t ^ (-α)
    q * ((1+s) ^ N) ^ (-α) * Real.log T ≤ I ∧
      I ≤ q * (s ^ N * c) ^ (-α) * Real.log T :=
  critical_log (mul_pos ha (Nat.cast_pos.mpr hN)) (h.measurable s α)
    (Real.rpow_pos_of_pos (pow_pos (add_pos zero_lt_one hs) N) _) hT (h.bounds hs ha)

theorem finite_rank_critical_diverges (h : Spectrum e c) (hs : 0 < s)
    (ha : 0 < α) (hN : 0 < N) :
    let q := α * (N : ℝ)
    Tendsto (fun T : ℝ => ∫ t in (1 : ℝ)..T, q * t ^ (q-1) * determinant s e t ^ (-α))
      atTop atTop := by
  have hpos := mul_pos (mul_pos ha (Nat.cast_pos.mpr hN))
    (Real.rpow_pos_of_pos (pow_pos (add_pos zero_lt_one hs) N) (-α))
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.const_mul_atTop hpos)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (finite_rank_critical_log h hs ha hN hT).1

/-- At infinite rank assume the determinant growth estimate implied by
each Fredholm minor. Choose a single minor to dominate the tail. -/
theorem infinite_rank_integrable {D : ℝ → ℝ} (hm : Measurable D)
    (hD : ∀ t, 0 < t → 1 ≤ D t)
    (growth : ∀ j : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 1 ≤ t → L * t ^ j ≤ D t)
    (ha : 0 < α) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * D t ^ (-α)) (Ioi 0) := by
  have hunit : ∀ t : ℝ, 0 < t → 0 ≤ D t ^ (-α) ∧ D t ^ (-α) ≤ 1 := by
    intro t ht
    exact ⟨Real.rpow_nonneg (zero_le_one.trans (hD t ht)) _,
      Real.rpow_le_one_of_one_le_of_nonpos (hD t ht) (neg_nonpos.mpr ha.le)⟩
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨small_integrable hp (hm.pow_const _) hunit, ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (p / α)
  obtain ⟨L, hL, lower⟩ := growth j
  have hj' := (div_lt_iff₀ ha).mp hj
  have h := (integrableOn_Ioi_rpow_iff (s := p - 1 + -(α * j)) zero_lt_one).mpr
    (by linarith)
  refine (Integrable.const_mul h (p * L ^ (-α))).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 := zero_lt_one.trans_le ht1
  have he := Real.rpow_le_rpow_of_nonpos (mul_pos hL (pow_pos ht0 j)) (lower t ht1)
    (neg_nonpos.mpr ha.le)
  rw [convert_power ht0 hL] at he
  have hpos := mul_nonneg hp.le (Real.rpow_nonneg ht0.le (p - 1))
  rw [Real.norm_of_nonneg (mul_nonneg hpos (hunit t ht0).1), Real.rpow_add ht0]
  convert mul_le_mul_of_nonneg_left he hpos using 1
  ring

end

#print axioms tail_iff
#print axioms small_integrable
#print axioms window_iff
#print axioms determinant_bounds
#print axioms inverse_bounds
#print axioms finite_rank_iff
#print axioms critical_log
#print axioms finite_rank_critical_log
#print axioms finite_rank_critical_diverges
#print axioms infinite_rank_integrable

end GaussianClocks.LongWindow
