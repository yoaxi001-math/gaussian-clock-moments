import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Cancellation in the signed moment expansion

The rational factor in Theorem 8 is explicit. The gamma factors are
represented by an arbitrary function nonzero in the open right half-plane.
We do not evaluate the Mellin integral or prove any analytic continuation.
-/

namespace GaussianClocks.Cancellation

noncomputable section

/-- Order in (5.3). -/
def critical (α m : ℝ) : ℝ := 2 * α * (m + 1) / (m - 1) - m

def gap (α m : ℝ) : ℝ := 4 * α - critical α m - m

def mode (m ε β : ℝ) (j : ℕ) : ℂ :=
  ((m + ε : ℝ) : ℂ) + ((3 * j * β : ℝ) : ℂ) * Complex.I

def k (α m : ℝ) (z : ℂ) : ℂ := ((critical α m : ℂ) + z - α) / 3

def amplitude (z c : ℂ) : ℂ := 2 * c / (z * (z + 1))

def tail (z A : ℂ) : ℂ := 2 * (z - 3) * A / (z + 3)

def bracket (α m : ℝ) (z A : ℂ) : ℂ :=
  tail z A * k α m z - A * (α - k α m z)

/-- Product in the proof of Theorem 8, with beta written as a gamma quotient. -/
def coeff (Γ : ℂ → ℂ) (α m a : ℝ) (z c : ℂ) : ℂ :=
  ((critical α m : ℂ) / 3) * ((a : ℂ) ^ (-k α m z)) *
    (Γ (k α m z) * Γ (α - k α m z) / Γ α) * bracket α m z (amplitude z c)

/-- A denominator-cleared form of the factorization preceding (6.4). -/
theorem bracket_factor {α m : ℝ} (hm : 3 < m) (z A : ℂ) (hz : z + 3 ≠ 0) :
    bracket α m z A =
      A * (z - m) * ((z - 1) * (m - 1) + 4 * α) / ((m - 1) * (z + 3)) := by
  have hm1 : (m : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by linarith))
  unfold bracket tail k critical
  push_cast
  field_simp
  ring

theorem re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro heq
  rw [heq, Complex.zero_re] at hz
  exact lt_irrefl _ hz

/-- The cancellation at the leading mode is unconditional, even with a
completely unspecified gamma function. -/
theorem leading_cancel (Γ : ℂ → ℂ) (α m a : ℝ) (hm : 3 < m) (c : ℂ) :
    coeff Γ α m a m c = 0 := by
  have hz : (m : ℂ) + 3 ≠ 0 := re_pos_ne_zero (by norm_num; linarith)
  unfold coeff
  rw [bracket_factor hm _ _ hz]
  simp

theorem mode_re (m ε β : ℝ) (j : ℕ) : (mode m ε β j).re = m + ε := by
  simp [mode]

theorem k_strip {α m : ℝ} (ha : 0 < α) (hm : 3 < m)
    {z : ℂ} (hz : m < z.re) (hu : z.re - m < gap α m) :
    0 < (k α m z).re ∧ (k α m z).re < α := by
  have h : α < critical α m + m := by
    unfold critical
    rw [sub_add_cancel, lt_div_iff₀ (by linarith : 0 < m - 1)]
    nlinarith
  unfold gap at hu
  simp only [k, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  constructor <;> linarith

theorem bracket_ne_zero {α m : ℝ} (ha : 0 < α) (hm : 3 < m)
    {z c : ℂ} (hz : m < z.re) (hc : c ≠ 0) :
    bracket α m z (amplitude z c) ≠ 0 := by
  have hm1 : (m : ℂ) - 1 ≠ 0 := re_pos_ne_zero (by norm_num; linarith)
  have hz3 : z + 3 ≠ 0 := re_pos_ne_zero (by norm_num; linarith)
  have hA : amplitude z c ≠ 0 := by
    apply div_ne_zero (mul_ne_zero (by norm_num) hc)
    exact mul_ne_zero (re_pos_ne_zero (by linarith))
      (re_pos_ne_zero (by norm_num; linarith))
  have hzm : z - (m : ℂ) ≠ 0 := re_pos_ne_zero (by norm_num; linarith)
  have hpoly : (z - 1) * ((m : ℂ) - 1) + 4 * α ≠ 0 := by
    apply re_pos_ne_zero
    norm_num [Complex.mul_re]
    nlinarith [mul_pos (show 0 < z.re - 1 by linarith) (show 0 < m - 1 by linarith)]
  rw [bracket_factor hm _ _ hz3]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hA hzm) hpoly) (mul_ne_zero hm1 hz3)

theorem gap_formula (α m : ℝ) (hm : 3 < m) :
    gap α m = 2 * α * (m - 3) / (m - 1) := by
  have hm1 : m - 1 ≠ 0 := by linarith
  unfold gap critical
  field_simp
  ring

/-- The third constraint of (6.1) is enough for the beta strip.
Equality here also covers the tail boundary in Theorem 9. -/
theorem eps_lt_gap {α m ε : ℝ} (ha : 0 < α) (hm : 3 < m)
    (he : ε ≤ gap α m * (m - 3) / m) : ε < gap α m := by
  have hg : 0 < gap α m := by
    rw [gap_formula α m hm]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine lt_of_le_of_lt he ?_
  rw [div_lt_iff₀ (show 0 < m by linarith)]
  nlinarith

/-- Given the zero-free property of gamma on the right half-plane, neither
the flux nor the threshold multiplier in (6.6) kills a nonzero mode.
The proof includes the complex power and checks the real parts of all
four gamma arguments. Taking c = 1 gives the paper's D_j. -/
theorem harmonic_nonzero {Γ : ℂ → ℂ} (hΓ : ∀ w : ℂ, 0 < w.re → Γ w ≠ 0)
    {α m a ε : ℝ} (ha : 0 < α) (hm : 3 < m) (hp : 0 < critical α m)
    (hbase : 0 < a) (he : 0 < ε) (hu : ε ≤ gap α m * (m - 3) / m)
    (β : ℝ) (j : ℕ) {c : ℂ} (hc : c ≠ 0) :
    let z := mode m ε β j
    let D := coeff Γ α m a z c
    D ≠ 0 ∧ D / Γ (α + k α m z) ≠ 0 := by
  let z := mode m ε β j
  have hzr : z.re = m + ε := mode_re m ε β j
  have hz : m < z.re := by linarith
  have hstrip := k_strip ha hm hz (by linarith [eps_lt_gap ha hm hu])
  have hΓk := hΓ (k α m z) hstrip.1
  have hΓα : Γ (α : ℂ) ≠ 0 := hΓ _ ha
  have hΓminus : Γ (α - k α m z) ≠ 0 := by
    apply hΓ
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [hstrip.2]
  have hΓplus : Γ (α + k α m z) ≠ 0 := by
    apply hΓ
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [hstrip.1]
  have hD : coeff Γ α m a z c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (bracket_ne_zero ha hm hz hc)
    · exact div_ne_zero (re_pos_ne_zero hp) (by norm_num)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (re_pos_ne_zero hbase))
    · exact div_ne_zero (mul_ne_zero hΓk hΓminus) hΓα
  exact ⟨hD, div_ne_zero hD hΓplus⟩

/-- Parameter arithmetic of the Matérn example in Section 6.1.
The last conjunct computes the expression for the trace in Section 5,
not a trace of an operator defined in Lean. -/
theorem matern_parameters :
    critical 3 4 = 6 ∧ (1 / 2 : ℝ) / 6 = 1 / 12 ∧
    gap 3 4 = 2 ∧ gap 3 4 * (4 - 3) / 4 = 1 / 2 ∧
    (1 / 2 : ℝ) < min (5 - 4) (4 - 3) ∧
    1 + gap 3 4 / 4 = 3 / 2 ∧ 2 * 3 - (1 + gap 3 4 / 4) = 9 / 2 ∧
    tail 4 (amplitude 4 (1 / 3)) = 1 / 105 := by
  norm_num [critical, gap, tail, amplitude]

end

end GaussianClocks.Cancellation

#print axioms GaussianClocks.Cancellation.bracket_factor
#print axioms GaussianClocks.Cancellation.leading_cancel
#print axioms GaussianClocks.Cancellation.k_strip
#print axioms GaussianClocks.Cancellation.bracket_ne_zero
#print axioms GaussianClocks.Cancellation.gap_formula
#print axioms GaussianClocks.Cancellation.eps_lt_gap
#print axioms GaussianClocks.Cancellation.harmonic_nonzero
#print axioms GaussianClocks.Cancellation.matern_parameters
