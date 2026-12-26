import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which power is smallest?

This file checks the real-variable optimization behind the powers in the
smooth, fractional and integer cases of the manuscript. The inputs are the
candidate powers. Their derivation from the random clocks, including the
logarithmic factors, requires separate analytic arguments.
-/

namespace GaussianClocks.Orders

noncomputable section

/-- Critical moment order associated with the first `k` modes. -/
def critical (a : ℝ) (k : ℕ) : ℝ := a * (k : ℝ) ^ 2

/-- Power of the scaling variable in a smooth mode. -/
def power (a p : ℝ) (k : ℕ) : ℝ :=
  a * k + (p - critical a k) / (2 * (k : ℝ) + 1)

/-- Last power at rank `N`, with slope zero for saturation or `1/m`
for a terminal fractional or logarithmic scale. -/
def terminal (a p : ℝ) (N : ℕ) (w : ℝ) : ℝ :=
  a * N + (p - critical a N) * w

variable {a p w : ℝ} {i j k : ℕ}

theorem critical_strict (ha : 0 < a) : StrictMono (critical a) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (Nat.cast_lt.mpr hij) (Nat.cast_nonneg i) (by decide : 2 ≠ 0)) ha

/-- Every nonnegative moment lies in a half-open branch interval. -/
theorem branch_exists (ha : 0 < a) (hp : 0 ≤ p) :
    ∃ k, critical a k ≤ p ∧ p < critical a (k + 1) := by
  have unbounded : ∃ j, p < critical a (j + 1) := by
    obtain ⟨j, hj⟩ := exists_nat_gt (p / a)
    refine ⟨j, ?_⟩
    have hjsq : (j : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    rw [critical, mul_comm]
    exact (div_lt_iff₀ ha).mp (hj.trans hjsq)
  refine ⟨Nat.find unbounded, ?_, Nat.find_spec unbounded⟩
  cases h : Nat.find unbounded with
  | zero => simpa [critical] using hp
  | succ k =>
    exact le_of_not_gt (Nat.find_min unbounded (m := k) (by omega))

theorem terminal_gap (a p w : ℝ) (k : ℕ) :
    power a p k - terminal a p (k + 1) w =
    (1 / (2 * (k : ℝ) + 1) - w) * (p - critical a (k + 1)) := by
  have h : 0 < 2 * (k : ℝ) + 1 := by positivity
  unfold power terminal critical
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem adjacent_gap (a p : ℝ) (k : ℕ) :
    power a p k - power a p (k + 1) =
    (1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) *
      (p - critical a (k + 1)) := by
  rw [← terminal_gap]
  simp [terminal, power, div_eq_mul_inv]

private theorem gap_pos (k : ℕ) :
    0 < 1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem adjacent_tie_iff :
    power a p k = power a p (k + 1) ↔ p = critical a (k + 1) := by
  rw [← sub_eq_zero, adjacent_gap, mul_eq_zero, or_iff_right (gap_pos k).ne', sub_eq_zero]

theorem step_down (h : critical a (k + 1) < p) :
    power a p (k + 1) < power a p k := by
  rw [← sub_pos, adjacent_gap]
  exact mul_pos (gap_pos k) (sub_pos.mpr h)

theorem step_up (h : p < critical a (k + 1)) :
    power a p k < power a p (k + 1) := by
  rw [← sub_neg, adjacent_gap]
  exact mul_neg_of_pos_of_neg (gap_pos k) (sub_neg.mpr h)

theorem beats_earlier (ha : 0 < a) (hl : critical a k < p) (hi : i < k) :
    power a p k < power a p i := by
  induction k with
  | zero => omega
  | succ j ih =>
    have h := step_down hl
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hij
    · exact h
    · exact h.trans (ih (((critical_strict ha) (Nat.lt_succ_self j)).trans hl) hij)

theorem beats_later (ha : 0 < a) (hr : p < critical a (k + 1)) (hj : k < j) :
    power a p k < power a p j := by
  induction j with
  | zero => omega
  | succ i ih =>
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hki
    · exact step_up hr
    · exact (ih hki).trans (step_up (hr.trans ((critical_strict ha) (Nat.succ_lt_succ hki))))

/-- In the interior the minimizer is unique, even over infinitely many modes. -/
theorem unique_interior (ha : 0 < a) (hl : critical a k < p)
    (hr : p < critical a (k + 1)) (hj : j ≠ k) :
    power a p k < power a p j := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact beats_earlier ha hl h
  · exact beats_later ha hr h

/-- At a positive threshold both adjacent powers equal the critical
value. Every other power is strictly larger. -/
theorem critical_pair (ha : 0 < a) (k : ℕ) :
    let q := critical a (k + 1)
    let v := a * ((k + 1 : ℕ) : ℝ)
    power a q k = v ∧ power a q (k + 1) = v ∧
      ∀ j, j ≠ k → j ≠ k + 1 → v < power a q j := by
  dsimp only
  have h₂ : power a (critical a (k + 1)) (k + 1) = a * ((k + 1 : ℕ) : ℝ) := by
    simp [power]
  have h₁ := (adjacent_tie_iff.mpr rfl).trans h₂
  refine ⟨h₁, h₂, ?_⟩
  intro j hj hj'
  by_cases hjk : j < k
  · rw [← h₁]
    exact beats_earlier ha ((critical_strict ha) (Nat.lt_succ_self k)) hjk
  · rw [← h₂]
    exact beats_later ha ((critical_strict ha) (Nat.lt_succ_self (k + 1))) (by omega)

/-- Exact characterization of the whole minimizing set. -/
theorem minimizer_iff (ha : 0 < a) (hp : 0 ≤ p) :
    (∀ j, power a p k ≤ power a p j) ↔
      critical a k ≤ p ∧ p ≤ critical a (k + 1) := by
  constructor
  · intro h
    constructor
    · cases k with
      | zero => simpa [critical] using hp
      | succ k => exact le_of_not_gt (fun h' => not_lt_of_ge (h k) (step_up h'))
    · exact le_of_not_gt (fun h' => not_lt_of_ge (h (k + 1)) (step_down h'))
  · rintro ⟨hl, hr⟩ j
    rcases lt_trichotomy j k with hj | rfl | hj
    · rcases hl.lt_or_eq with h | h
      · exact (beats_earlier ha h hj).le
      · subst p
        cases k with
        | zero => omega
        | succ k =>
          rw [← adjacent_tie_iff.mpr (rfl : critical a (k + 1) = _)]
          rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | h'
          · exact le_rfl
          · exact (beats_earlier ha ((critical_strict ha) (Nat.lt_succ_self k)) h').le
    · exact le_rfl
    · rcases hr.lt_or_eq with h | h
      · exact (beats_later ha h hj).le
      · rw [adjacent_tie_iff.mpr h]
        rcases (Nat.succ_le_of_lt hj).eq_or_lt with h' | h'
        · exact le_of_eq (congrArg (power a p) h')
        · exact (beats_later ha (h.trans_lt ((critical_strict ha)
            (Nat.lt_succ_self (k + 1)))) h').le

/-- A terminal branch of slope strictly below the preceding one first
ties the last smooth branch at the cutoff. Beyond it the terminal
branch strictly beats every available smooth branch. -/
theorem terminal_regimes (ha : 0 < a) (hw : w < 1 / (2 * (k : ℝ) + 1)) (p : ℝ) :
    let t := terminal a p (k + 1) w
    let q := critical a (k + 1)
    (p < q → power a p k < t) ∧
    (p = q → power a p k = t ∧ ∀ j < k, t < power a p j) ∧
    (q < p → ∀ j ≤ k, t < power a p j) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hl
    rw [← sub_neg, terminal_gap]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hw) (sub_neg.mpr hl)
  · intro heq
    have h : power a p k = terminal a p (k + 1) w := by
      rw [← sub_eq_zero, terminal_gap, heq, sub_self, mul_zero]
    refine ⟨h, ?_⟩
    intro j hj
    rw [← h]
    exact beats_earlier ha ((critical_strict ha (Nat.lt_succ_self k)).trans_eq heq.symm) hj
  · intro hr j hj
    have h : terminal a p (k + 1) w < power a p k := by
      rw [← sub_pos, terminal_gap]
      exact mul_pos (sub_pos.mpr hw) (sub_pos.mpr hr)
    rcases hj.eq_or_lt with rfl | h'
    · exact h
    · exact h.trans (beats_earlier ha
        ((critical_strict ha (Nat.lt_succ_self k)).trans hr) h')

/-- At finite rank the last power is constant in the moment order. -/
theorem finite_saturation (ha : 0 < a) (hp : critical a (k + 1) < p) (hj : j ≤ k) :
    a * ((k + 1 : ℕ) : ℝ) < power a p j := by
  have hw : (0 : ℝ) < 1 / (2 * (k : ℝ) + 1) := by positivity
  simpa [terminal] using (terminal_regimes ha hw p).2.2 hp j hj

/-- For the fractional case set `m = 2ν+1` and `r = k+1`.
The proof also covers the terminal integer scale `m = 2r+1`. -/
theorem final_scale {m : ℝ} (ha : 0 < a) (hm : 2 * (k : ℝ) + 1 < m)
    (hp : critical a (k + 1) < p) (hj : j ≤ k) :
    a * ((k + 1 : ℕ) : ℝ) + (p - critical a (k + 1)) / m < power a p j := by
  have hw := one_div_lt_one_div_of_lt (by positivity) hm
  simpa [terminal, div_eq_mul_inv] using (terminal_regimes ha hw p).2.2 hp j hj

/-- The integer endpoint changes the sign of `b - a`. At this point the
ordinary power is exactly `a * (n+1)`. This statement says nothing about
the logarithmic factors. -/
theorem integer_endpoint (a p : ℝ) (n : ℕ) :
    let b := (p - critical a n) / (2 * (n : ℝ) + 1)
    let q := critical a (n + 1)
    (b < a ↔ p < q) ∧ (b = a ↔ p = q) ∧ (a < b ↔ q < p) ∧
      power a q n = a * ((n + 1 : ℕ) : ℝ) := by
  dsimp only
  have h : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hq : critical a (n + 1) = critical a n + a * (2 * (n : ℝ) + 1) := by
    unfold critical
    rw [Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ h, hq]
    constructor <;> intro hp <;> linarith
  · rw [div_eq_iff h.ne', hq]
    constructor <;> intro hp <;> linarith
  · rw [lt_div_iff₀ h, hq]
    constructor <;> intro hp <;> linarith
  · rw [adjacent_tie_iff.mpr rfl]
    simp [power]

/-! ## Optimization over the logarithmic window scale

For t = s^(-u), the j-th determinant monomial is s^(j-u*j^2).
Including the moment weight gives the family of lines below. We reason
about all its upper bounds directly, without assigning a supremum to
an unbounded family at u = 0.
-/

/-- Cost from the j-th monomial and the moment weight. -/
def mode (a p : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  a * j + (p - critical a j) * u

/-- A number that bounds the entire family at one scale. -/
def Bounds (a p u q : ℝ) : Prop := ∀ j : ℕ, mode a p j u ≤ q

/-- Scale where modes k and k+1 meet. -/
def scale (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) + 1)

variable {u q : ℝ}

theorem mode_difference (a p u : ℝ) (j k : ℕ) :
    mode a p j u - mode a p k u =
      a * ((j : ℝ) - k) * (1 - ((j : ℝ) + k) * u) := by
  unfold mode critical
  ring

theorem mode_step (a p u : ℝ) (k : ℕ) :
    mode a p (k + 1) u - mode a p k u =
      a * (1 - (2 * (k : ℝ) + 1) * u) := by
  rw [mode_difference, Nat.cast_add, Nat.cast_one]
  ring

/-- Neighboring slope tests imply dominance over every mode. -/
theorem mode_dominates (ha : 0 < a) (hu : 0 ≤ u)
    (lo : 1 ≤ (2 * (k : ℝ) + 1) * u) (hi : (2 * (k : ℝ) - 1) * u ≤ 1) :
    Bounds a p u (mode a p k u) := by
  intro j
  rw [← sub_nonpos, mode_difference]
  rcases lt_trichotomy j k with hj | rfl | hj
  · have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hsum : ((j : ℝ) + k) * u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) + k ≤ 2 * k - 1) hu).trans hi
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (by linarith)))
      (sub_nonneg.mpr hsum)
  · simp
  · have hj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
    have hsum : 1 ≤ ((j : ℝ) + k) * u :=
      lo.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * (k : ℝ) + 1 ≤ j + k) hu)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha.le (sub_nonneg.mpr (by linarith))) (sub_nonpos.mpr hsum)

private theorem scale_identity (k : ℕ) : (2 * (k : ℝ) + 1) * scale k = 1 :=
  mul_one_div_cancel (by positivity)

private theorem modes_at_scale (a p : ℝ) (k : ℕ) :
    mode a p k (scale k) = power a p k ∧
    mode a p (k + 1) (scale k) = power a p k := by
  have h : mode a p k (scale k) = power a p k := by
    simp [mode, scale, power, div_eq_mul_inv]
  refine ⟨h, ?_⟩
  rw [← h, ← sub_eq_zero, mode_step, scale_identity]
  ring

/-- The bound on the candidate scale is attained by both neighbors. -/
theorem bound_at_scale (ha : 0 < a) (p : ℝ) (k : ℕ) :
    Bounds a p (scale k) (power a p k) := by
  rw [← (modes_at_scale a p k).1]
  have hs : 0 ≤ scale k := by unfold scale; positivity
  exact mode_dominates ha hs (scale_identity k).ge
    ((mul_le_mul_of_nonneg_right (by linarith : 2 * (k : ℝ) - 1 ≤ 2 * k + 1) hs).trans
      (scale_identity k).le)

/-- Global lower bound on every feasible height at every window scale. -/
theorem envelope_lower (hl : critical a k ≤ p) (hr : p ≤ critical a (k + 1))
    (hb : Bounds a p u q) : power a p k ≤ q := by
  rcases le_total (scale k) u with hs | hs
  · rw [← (modes_at_scale a p k).1]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hl)) (a * k)).trans
      (hb k)
  · rw [← (modes_at_scale a p k).2]
    exact (add_le_add_left (mul_le_mul_of_nonpos_left hs (sub_nonpos.mpr hr))
      (a * ((k + 1 : ℕ) : ℝ))).trans (hb (k + 1))

/-- Strictly inside a branch only one window scale reaches the minimum. -/
theorem unique_scale (ha : 0 < a) (hl : critical a k < p) (hr : p < critical a (k + 1)) :
    Bounds a p u (power a p k) ↔ u = scale k := by
  constructor
  · intro hb
    rcases lt_trichotomy (scale k) u with hs | hs | hs
    · have h := hb k
      rw [← (modes_at_scale a p k).1] at h
      exact False.elim (not_lt_of_ge h (add_lt_add_left
        (mul_lt_mul_of_pos_left hs (sub_pos.mpr hl)) (a * k)))
    · exact hs.symm
    · have h := hb (k + 1)
      rw [← (modes_at_scale a p k).2] at h
      exact False.elim (not_lt_of_ge h (add_lt_add_left
        (mul_lt_mul_of_neg_left hs (sub_neg.mpr hr)) (a * ((k + 1 : ℕ) : ℝ))))
  · rintro rfl
    exact bound_at_scale ha p k

/-- At order a*(k+1)^2 the minimizing scales form the whole closed interval
[1/(2k+3), 1/(2k+1)]. -/
theorem critical_plateau (ha : 0 < a) (k : ℕ) (u : ℝ) :
    Bounds a (critical a (k + 1)) u (a * ((k + 1 : ℕ) : ℝ)) ↔
      scale (k + 1) ≤ u ∧ u ≤ scale k := by
  rw [show a * ((k + 1 : ℕ) : ℝ) =
      mode a (critical a (k + 1)) (k + 1) u by simp [mode]]
  have h₁ : 0 < 2 * (k : ℝ) + 1 := by positivity
  have h₂ : 0 < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  constructor
  · intro hb
    have hu := sub_nonpos.mpr (hb ((k + 1) + 1))
    have hv := sub_nonneg.mpr (hb k)
    rw [mode_step] at hu hv
    constructor
    · by_contra! h
      have hlt := mul_lt_mul_of_pos_left h h₂
      rw [scale_identity] at hlt
      exact not_lt_of_ge hu (mul_pos ha (sub_pos.mpr hlt))
    · by_contra! h
      have hlt := mul_lt_mul_of_pos_left h h₁
      rw [scale_identity] at hlt
      exact not_lt_of_ge hv (mul_neg_of_pos_of_neg ha (sub_neg.mpr hlt))
  · rintro ⟨hlo, hhi⟩
    have hs : 0 < scale (k + 1) := by unfold scale; positivity
    apply mode_dominates ha (hs.le.trans hlo)
    · exact (scale_identity (k + 1)).ge.trans (mul_le_mul_of_nonneg_left hlo h₂.le)
    · rw [show 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 by
        rw [Nat.cast_add, Nat.cast_one]; ring]
      exact (mul_le_mul_of_nonneg_left hhi h₁.le).trans (scale_identity k).le

end

#print axioms branch_exists
#print axioms adjacent_tie_iff
#print axioms minimizer_iff
#print axioms unique_interior
#print axioms critical_pair
#print axioms terminal_regimes
#print axioms finite_saturation
#print axioms final_scale
#print axioms integer_endpoint
#print axioms bound_at_scale
#print axioms envelope_lower
#print axioms unique_scale
#print axioms critical_plateau

end GaussianClocks.Orders
