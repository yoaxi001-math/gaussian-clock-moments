import RootStability
import CrossingCounts

/-!
Theorem 8, necessary direction after the analytic and Fourier inputs.
The functions in `periods` are the normalized differences on a single
fixed interval, translated by successive periods.  The list `orders`
encodes zero multiplicities minus one, in the convention of CrossingCounts.
-/

open Set Filter
namespace GaussianClocks

open Stability Crossings

/-- Data to transfer the counts of a simple limiting profile. -/
structure Profile (a b : ℝ) (periods : ℕ → ℝ → ℝ) (orders : List ℕ) where
  f : ℝ → ℝ
  hc : ContinuousOn f (Icc a b)
  hd : ContinuousOn (deriv f) (Icc a b)
  finite : (zeros f a b).Finite
  roots : ∀ x ∈ zeros f a b, x ∈ Ioo a b ∧ deriv f x ≠ 0
  lengths : (zeros f a b).ncard = orders.length
  simpleList : simple orders
  closure : across orders true = true
  continuous : ∀ᶠ i in atTop, ContinuousOn (periods i) (Icc a b)
  values : Approaches atTop periods f (Icc a b)
  derivatives : Approaches atTop (fun i => deriv (periods i)) (deriv f) (Icc a b)

/-- All roots are simple and interior, and there are exactly `n`. -/
def HasCount (a b : ℝ) (g : ℝ → ℝ) (n : ℕ) : Prop :=
  (zeros g a b).Finite ∧ (zeros g a b).ncard = n ∧
    ∀ x ∈ zeros g a b, x ∈ Ioo a b ∧ deriv g x ≠ 0

theorem Profile.transfer {a b : ℝ} {g : ℕ → ℝ → ℝ} {q : List ℕ}
    (h : Profile a b g q) : ∀ᶠ i in atTop, HasCount a b (g i) q.length := by
  have e := stable_zeros h.hc h.hd h.finite h.roots h.continuous h.values h.derivatives
  exact e.mono fun _ t => ⟨t.1, t.2.1.trans h.lengths, t.2.2⟩

/-- Fixed counts work simultaneously on every sufficiently late period.
Fourier estimates, the steps of the gamma recurrence, and convergence
of the actual clock profiles are inputs to this implication. -/
theorem eventual_band_counts {a b : ℝ} {F M : ℕ → ℝ → ℝ}
    (p : List ℕ) (y : ℕ → List ℕ) (k J : ℕ)
    (hF : Profile a b F (y 0)) (hM : Profile a b M p)
    (step : ∀ h, Step (y h) (y (h + 1)))
    (diminish : ∀ h, variation (y (h + 1)) ≤ variation p)
    (low : 2 * k ≤ variation (y 0)) (high : total p ≤ 2 * J) :
    ∃ r n : ℕ, k ≤ r ∧ r ≤ n ∧ n ≤ J ∧
      ∀ᶠ i in atTop, HasCount a b (F i) (2 * r) ∧ HasCount a b (M i) (2 * n) := by
  obtain ⟨r, n, hr, hn, hkr, hrn, hnj⟩ := band_counts p y k J step diminish
    hF.closure hM.closure hF.simpleList hM.simpleList low high
  refine ⟨r, n, hkr, hrn, hnj, ?_⟩
  rw [← hr, ← hn]
  exact hF.transfer.and hM.transfer

#print axioms Profile.transfer
#print axioms eventual_band_counts
end GaussianClocks
