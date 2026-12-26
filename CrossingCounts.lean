import Std

/-!
Finite counting argument for Theorem 8 of the accompanying manuscript.

Each list entry m represents one distinct zero of order m + 1.  A zero
changes the sign exactly when that order is odd.  In the application the
lists describe the zeros of y_h = S_{A+h} P on a circle.  The hypotheses
about the recurrence, variation and Fourier bounds are explicit below.
-/

namespace GaussianClocks.Crossings

def weighted (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => w m + weighted w ms

theorem weighted_append (w : Nat → Nat) (xs ys : List Nat) :
    weighted w (xs ++ ys) = weighted w xs + weighted w ys := by
  induction xs with
  | nil => simp [weighted]
  | cons m ms ih => simp [weighted, ih, Nat.add_assoc]

theorem weighted_perm (w : Nat → Nat) {xs ys : List Nat} (p : xs.Perm ys) :
    weighted w xs = weighted w ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [weighted, ih]
  | swap a b l => simp only [weighted]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Total multiplicity Z. -/
def total := weighted (fun m => m + 1)

/-- Number V of strict changes of sign. -/
def variation := weighted (fun m => (m + 1) % 2)

/-- Count each zero with its order truncated at d + 1. -/
def capped (d : Nat) := weighted (fun m => min m d + 1)

def simple (xs : List Nat) : Prop := ∀ m ∈ xs, m = 0

theorem variation_le_length (xs : List Nat) : variation xs ≤ xs.length := by
  unfold variation
  induction xs with
  | nil => exact Nat.le_refl _
  | cons m ms ih => simp only [weighted, List.length_cons]; omega

theorem length_le_total (xs : List Nat) : xs.length ≤ total xs := by
  unfold total
  induction xs with
  | nil => exact Nat.le_refl _
  | cons m ms ih => simp only [weighted, List.length_cons]; omega

theorem total_le_length_iff (xs : List Nat) : total xs ≤ xs.length ↔ simple xs := by
  induction xs with
  | nil => simp [total, weighted, simple]
  | cons m ms ih =>
    have h := length_le_total ms
    have hsim : simple (m :: ms) ↔ m = 0 ∧ simple ms := by simp [simple]
    have hsum : total (m :: ms) = m + 1 + total ms := rfl
    rw [hsim, ← ih, hsum, List.length_cons]
    omega

theorem variation_of_simple (xs : List Nat) (h : simple xs) :
    variation xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    have ht : simple ms := fun n hn => h n (List.mem_cons_of_mem _ hn)
    have hm : m = 0 := h m (by simp)
    have hv : variation (m :: ms) = (m + 1) % 2 + variation ms := rfl
    rw [hv, ih ht, hm, List.length_cons]
    omega

/-- Propagate the initial sign past all roots, in order. -/
def across : List Nat → Bool → Bool
  | [], s => s
  | m :: ms, s => across ms (if m % 2 = 0 then !s else s)

def bit : Bool → Nat
  | false => 0
  | true => 1

theorem sign_parity (xs : List Nat) (s : Bool) :
    bit (across xs s) = (bit s + variation xs) % 2 := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons m ms ih =>
    have hv : variation (m :: ms) = (m + 1) % 2 + variation ms := rfl
    rw [across, ih, hv]
    split <;> cases s <;> simp [bit] <;> omega

/-- A closed sign trace has an even count, including the empty trace. -/
theorem cyclic_even (xs : List Nat) (h : across xs true = true) :
    variation xs = 2 * (variation xs / 2) := by
  have eq := sign_parity xs true
  rw [h, bit] at eq
  omega

theorem arc_variation (arcs : List (List Nat))
    (h : ∀ a ∈ arcs, across a true = false) :
    arcs.length ≤ variation arcs.flatten := by
  induction arcs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have h₁ := sign_parity a true
    rw [h a (by simp), bit, bit] at h₁
    have h₂ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hv : variation (a :: as).flatten = variation a + variation as.flatten :=
      weighted_append _ _ _
    rw [hv, List.length_cons]
    omega

/-- Differentiating the leading Taylor term removes the simple zeros
and reduces each remaining order by one. -/
def residual : List Nat → List Nat
  | [] => []
  | 0 :: ms => residual ms
  | (m + 1) :: ms => m :: residual ms

/-- Local analytic input.  Each old gap has opposite end signs in the
next profile.  Its interior zeros form one list.  The extra list permits
untracked roots, in particular when the old profile had no zeros. -/
def Step (xs ys : List Nat) : Prop :=
  ∃ (arcs : List (List Nat)) (extra : List Nat),
    arcs.length = xs.length ∧
    (∀ a ∈ arcs, across a true = false) ∧
    ys.Perm (residual xs ++ arcs.flatten ++ extra)

theorem step_variation {xs ys : List Nat} (h : Step xs ys) :
    xs.length ≤ variation ys := by
  obtain ⟨arcs, extra, hlen, hsign, perm⟩ := h
  have h₁ := arc_variation arcs hsign
  unfold variation at *
  rw [weighted_perm _ perm, weighted_append, weighted_append]
  omega

theorem cap_zero (xs : List Nat) : capped 0 xs = xs.length := by
  unfold capped
  induction xs with
  | nil => rfl
  | cons m ms ih => simp only [weighted, List.length_cons]; omega

theorem cap_ge_length (d : Nat) (xs : List Nat) : xs.length ≤ capped d xs := by
  unfold capped
  induction xs with
  | nil => exact Nat.le_refl _
  | cons m ms ih => simp only [weighted, List.length_cons]; omega

theorem cap_full (d : Nat) (xs : List Nat) (h : total xs ≤ d + 1) :
    capped d xs = total xs := by
  unfold total at *
  unfold capped
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    simp only [weighted] at *
    rw [ih (by omega), Nat.min_eq_left (by omega)]

theorem cap_next (d : Nat) (xs : List Nat) :
    capped (d + 1) xs = xs.length + capped d (residual xs) := by
  unfold capped
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [weighted, List.length_cons, residual] <;> omega

/-- Truncation makes the budget at one stage a lower bound for the next
stage with one less unit of truncation depth. -/
theorem step_budget {xs ys : List Nat} (h : Step xs ys) (d : Nat) :
    capped (d + 1) xs ≤ capped d ys := by
  obtain ⟨arcs, extra, hlen, hsign, perm⟩ := h
  have h₁ := arc_variation arcs hsign
  have h₂ := variation_le_length arcs.flatten
  have h₃ := cap_ge_length d arcs.flatten
  rw [cap_next]
  unfold capped at *
  rw [weighted_perm _ perm, weighted_append, weighted_append]
  omega

theorem propagate (y : Nat → List Nat) (step : ∀ h, Step (y h) (y (h + 1)))
    (i d : Nat) : capped d (y i) ≤ (y (i + d)).length := by
  induction d generalizing i with
  | zero => simp [cap_zero]
  | succ d ih =>
    have h := ih (i + 1)
    rw [show i + 1 + d = i + d.succ by omega] at h
    exact Nat.le_trans (step_budget (step i) d) h

/-- The finite-depth estimate Z(y₀) ≤ D(y_d) ≤ V(y_{d+1}).
In the manuscript one may take d = 2J. -/
theorem multiplicity_chain (y : Nat → List Nat) (step : ∀ h, Step (y h) (y (h + 1)))
    (d : Nat) (bound : total (y 0) ≤ d + 1) :
    total (y 0) ≤ (y d).length ∧ (y d).length ≤ variation (y (d + 1)) := by
  have h := propagate y step 0 d
  rw [Nat.zero_add, cap_full d _ bound] at h
  exact ⟨h, step_variation (step d)⟩

/-- Only variation control is needed for the later profiles. No degree
bound is required if the depth can be chosen after seeing the first list. -/
theorem multiplicity_le_variation (p : List Nat) (y : Nat → List Nat)
    (step : ∀ h, Step (y h) (y (h + 1)))
    (diminish : ∀ h, variation (y (h + 1)) ≤ variation p) :
    total (y 0) ≤ variation p := by
  let d := total (y 0)
  obtain ⟨a, b⟩ := multiplicity_chain y step d (Nat.le_succ _)
  exact Nat.le_trans a (Nat.le_trans b (diminish d))

/-- The unsplit profile in the construction attains the input count.
Its output then has no multiple zeros. -/
theorem simple_of_saturation (p : List Nat) (y : Nat → List Nat)
    (step : ∀ h, Step (y h) (y (h + 1)))
    (diminish : ∀ h, variation (y (h + 1)) ≤ variation p)
    (matchCount : variation p ≤ variation (y 0)) : simple (y 0) := by
  have h := multiplicity_le_variation p y step diminish
  exact (total_le_length_iff _).mp
    (Nat.le_trans h (Nat.le_trans matchCount (variation_le_length _)))

/-- Necessary band inequalities for simple profiles. The hypotheses
include sign closure, local recurrence data, variation control, and the
Sturm–Hurwitz and degree estimates. -/
theorem band_counts (p : List Nat) (y : Nat → List Nat) (k J : Nat)
    (step : ∀ h, Step (y h) (y (h + 1)))
    (diminish : ∀ h, variation (y (h + 1)) ≤ variation p)
    (periodicF : across (y 0) true = true) (periodicM : across p true = true)
    (simpleF : simple (y 0)) (simpleM : simple p)
    (low : 2 * k ≤ variation (y 0)) (high : total p ≤ 2 * J) :
    ∃ r n : Nat, (y 0).length = 2 * r ∧ p.length = 2 * n ∧
      k ≤ r ∧ r ≤ n ∧ n ≤ J := by
  have hF := cyclic_even (y 0) periodicF
  have hM := cyclic_even p periodicM
  have a := variation_of_simple (y 0) simpleF
  have b := variation_of_simple p simpleM
  have c := multiplicity_le_variation p y step diminish
  have e := length_le_total (y 0)
  have d := length_le_total p
  exact ⟨variation (y 0) / 2, variation p / 2, by omega⟩

#print axioms multiplicity_chain
#print axioms multiplicity_le_variation
#print axioms simple_of_saturation
#print axioms band_counts

end GaussianClocks.Crossings
