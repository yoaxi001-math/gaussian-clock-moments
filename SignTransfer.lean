import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
The sign transfer and intermediate-value step for Theorem 7.
The zero-area argument and the random-threshold argument give independent
ways to produce a negative intermediate threshold.
-/

open MeasureTheory Set

namespace GaussianClocks.SignTransfer

def positiveNearZero (M : ℝ → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d → 0 < M x

def positiveAtInfinity (M : ℝ → ℝ) : Prop :=
  ∃ R : ℝ, ∀ x : ℝ, R < x → 0 < M x

def twoRoots (M : ℝ → ℝ) : Prop :=
  ∃ a x b : ℝ, 0 < a ∧ a < x ∧ x < b ∧ M a = 0 ∧ M x < 0 ∧ M b = 0

/-- No density formula or independence is needed once the averaging
identity holds at the chosen positive flux. -/
theorem negative_of_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} {M F : ℝ → ℝ} {s : ℝ}
    (hU : ∀ᵐ ω ∂μ, 0 < U ω) (hs : 0 < s)
    (havg : F s = ∫ ω, M (U ω / s) ∂μ) (hneg : F s < 0) :
    ∃ x : ℝ, 0 < x ∧ M x < 0 := by
  by_contra! hn
  apply not_le_of_gt hneg
  rw [havg]
  apply integral_nonneg_of_ae
  filter_upwards [hU] with ω hω
  exact hn _ (div_pos hω hs)

/-- The area proof in the manuscript.  Strict positivity on a nonempty
interval contradicts the vanishing integral if M never goes negative. -/
theorem negative_of_zero_area {M : ℝ → ℝ} (hleft : positiveNearZero M)
    (hi : IntegrableOn M (Ioi 0)) (hz : (∫ x in Ioi 0, M x) = 0) :
    ∃ x : ℝ, 0 < x ∧ M x < 0 := by
  by_contra! hn
  obtain ⟨d, hd, hpos⟩ := hleft
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] M := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact hn x hx
  have hlt : 0 < ∫ x in Ioi 0, M x := by
    apply (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr
    have hsub : Ioo 0 d ⊆ Function.support M :=
      fun x hx => (hpos x hx.1 hx.2).ne'
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hd
  exact hlt.ne' hz

theorem threshold_roots {M : ℝ → ℝ} (hc : ContinuousOn M (Ioi 0))
    (hleft : positiveNearZero M) (hright : positiveAtInfinity M)
    (hneg : ∃ x : ℝ, 0 < x ∧ M x < 0) : twoRoots M := by
  obtain ⟨d, hd, hpos⟩ := hleft
  obtain ⟨R, hbig⟩ := hright
  obtain ⟨x, hx, hmx⟩ := hneg
  obtain ⟨l, hl, hl'⟩ := exists_between (lt_min hd hx)
  obtain ⟨hld, hlx⟩ := lt_min_iff.mp hl'
  obtain ⟨r, hr⟩ := exists_gt (max x R)
  obtain ⟨hxr, hRr⟩ := max_lt_iff.mp hr
  have hcl : ContinuousOn M (Icc l x) := hc.mono (fun _ ht => hl.trans_le ht.1)
  have hcr : ContinuousOn M (Icc x r) := hc.mono (fun _ ht => hx.trans_le ht.1)
  obtain ⟨a, ha, hma⟩ := intermediate_value_Ioo' hlx.le hcl
    (show (0 : ℝ) ∈ Ioo (M x) (M l) from ⟨hmx, hpos l hl hld⟩)
  obtain ⟨b, hb, hmb⟩ := intermediate_value_Ioo hxr.le hcr
    (show (0 : ℝ) ∈ Ioo (M x) (M r) from ⟨hmx, hbig r hRr⟩)
  exact ⟨a, x, b, hl.trans ha.1, ha.2, hb.1, hma, hmx, hmb⟩

theorem flux_root {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0))
    {s : ℝ} (hs : 0 < s) (hneg : F s < 0) (hright : positiveAtInfinity F) :
    ∃ r : ℝ, s < r ∧ F r = 0 := by
  obtain ⟨R, hpos⟩ := hright
  obtain ⟨b, hb⟩ := exists_gt (max s R)
  obtain ⟨hsb, hbR⟩ := max_lt_iff.mp hb
  have hcc : ContinuousOn F (Icc s b) := hc.mono (fun _ ht => hs.trans_le ht.1)
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hsb.le hcc
    (show (0 : ℝ) ∈ Ioo (F s) (F b) from ⟨hneg, hpos b hbR⟩)
  exact ⟨r, hr.1, hfr⟩

theorem crossings_of_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} {M F : ℝ → ℝ}
    (hU : ∀ᵐ ω ∂μ, 0 < U ω)
    (havg : ∀ s : ℝ, 0 < s → F s = ∫ ω, M (U ω / s) ∂μ)
    (hm : ContinuousOn M (Ioi 0)) (hf : ContinuousOn F (Ioi 0))
    (hleft : positiveNearZero M) (hright : positiveAtInfinity M)
    (hsmall : ∃ s : ℝ, 0 < s ∧ F s < 0) (hlarge : positiveAtInfinity F) :
    twoRoots M ∧ ∃ r : ℝ, 0 < r ∧ F r = 0 := by
  obtain ⟨s, hs, hneg⟩ := hsmall
  obtain ⟨r, hr, hfr⟩ := flux_root hf hs hneg hlarge
  exact ⟨threshold_roots hm hleft hright (negative_of_average hU hs (havg s hs) hneg),
    r, hs.trans hr, hfr⟩

#print axioms negative_of_zero_area
#print axioms threshold_roots
#print axioms crossings_of_average

end GaussianClocks.SignTransfer
