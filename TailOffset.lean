import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
Sign of the tail coefficient and suppression of small oscillations,
Section 6.1.  The expansion that produces the coefficient is not assumed
in the sign lemma.  The last lemma takes a vanishing remainder as input.
-/
open MeasureTheory Filter Topology
namespace GaussianClocks.Tail

/-- Only positivity on positive arguments and the two indicated recurrence
steps of the gamma function are required. -/
theorem reflected_positive {G : ℝ → ℝ} {q : ℝ} (h1 : 1 < q) (h2 : q < 2)
    (positive : ∀ x, 0 < x → 0 < G x)
    (recurrence : ∀ x, x ≠ 0 → G (x + 1) = x * G x) : 0 < G (-q) := by
  have h := positive (-q + 1 + 1) (by linarith)
  rw [recurrence (-q + 1) (by linarith), recurrence (-q) (by linarith), ← mul_assoc] at h
  have hprod : 0 < (-q + 1) * (-q) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact (mul_pos_iff.mp h).resolve_right (fun ht => (not_le_of_gt hprod) ht.1.le) |>.2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}

theorem moment_positive (q : ℝ) (hz : ∀ᵐ x ∂μ, 0 ≤ Z x)
    (mean : 0 < ∫ x, Z x ∂μ) (hi : Integrable (fun x => Z x ^ q) μ) :
    0 < ∫ x, Z x ^ q ∂μ := by
  have hn : 0 ≤ᵐ[μ] (fun x => Z x ^ q) :=
    hz.mono (fun _ h => Real.rpow_nonneg h _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro heq
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq.symm
  have hZ : Z =ᵐ[μ] 0 := by
    filter_upwards [hz, hzero] with x hx hy
    rcases hx.eq_or_lt with h | h
    · exact h.symm
    · exact ((Real.rpow_pos_of_pos h q).ne' hy).elim
  exact mean.ne' ((integral_congr_ae hZ).trans (by simp))

/-- If the spectral expression for K* is available, the sign is strict.
The identities characterizing the gamma factors remain explicit inputs. -/
theorem coefficient_negative {G : ℝ → ℝ} {p m a q : ℝ}
    (α : ℝ) (hp : 0 < p) (hm : 0 < m) (ha : 0 < a)
    (h1 : 1 < q) (h2 : q < 2)
    (positive : ∀ x, 0 < x → 0 < G x)
    (recurrence : ∀ x, x ≠ 0 → G (x + 1) = x * G x)
    (hz : ∀ᵐ x ∂μ, 0 ≤ Z x)
    (mean : 0 < ∫ x, Z x ∂μ) (hi : Integrable (fun x => Z x ^ q) μ) :
    -(p / m) * a ^ (-α) * G (-q) * (∫ x, Z x ^ q ∂μ) < 0 := by
  have h := reflected_positive h1 h2 positive recurrence
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hp hm))
      (Real.rpow_pos_of_pos ha (-α))) h) (moment_positive q hz mean hi)

/-- A fixed gap from the negative offset suffices for eventual negativity.
The amplitude estimate only needs to hold eventually. -/
theorem suppression {ι : Type*} {L : Filter ι} {f wave : ι → ℝ} {K A : ℝ}
    (gap : A < -K) (amp : ∀ᶠ i in L, |wave i| ≤ A)
    (error : Tendsto (fun i => f i - (K + wave i)) L (𝓝 0)) :
    ∀ᶠ i in L, f i < 0 := by
  have bound := error.eventually (Iio_mem_nhds (show (0 : ℝ) < -(K + A) by linarith))
  refine (amp.and bound).mono ?_
  intro i hi
  have h₁ : wave i ≤ A := (le_abs_self _).trans hi.1
  have h₂ : f i - (K + wave i) < -(K + A) := hi.2
  linarith

#print axioms reflected_positive
#print axioms moment_positive
#print axioms coefficient_negative
#print axioms suppression
end GaussianClocks.Tail
