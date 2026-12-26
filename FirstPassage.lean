import ClockIntegrals

/-!
First passage defined by an infimum, with the cap inserted into the
candidate set so that a path which never hits still contributes T.
-/

open MeasureTheory Set Filter
open GaussianClocks.ClockIntegrals

namespace GaussianClocks.FirstPassage

noncomputable section

def candidates (g : ℝ → ℝ) (T x : ℝ) : Set ℝ :=
  {T} ∪ (Icc 0 T ∩ g ⁻¹' Ici x)

def first (g : ℝ → ℝ) (T x : ℝ) : ℝ := sInf (candidates g T x)

theorem first_spec {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (x : ℝ)
    (hc : ContinuousOn g (Icc 0 T)) (hm : MonotoneOn g (Icc 0 T)) :
    first g T x ∈ Icc 0 T ∧ ∀ t ∈ Ico 0 T, (t < first g T x ↔ g t < x) := by
  have hcl : IsClosed (candidates g T x) :=
    isClosed_singleton.union (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hs : candidates g T x ⊆ Icc 0 T := by
    intro u hu
    rcases hu with he | hi
    · exact (show u = T from he).symm ▸ (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)
    · exact hi.1
  have hb : BddBelow (candidates g T x) := ⟨0, fun _ hu => (hs hu).1⟩
  have hi : first g T x ∈ candidates g T x :=
    hcl.csInf_mem ⟨T, Or.inl rfl⟩ hb
  refine ⟨hs hi, ?_⟩
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  constructor
  · intro he
    by_contra! hxt
    have hmem : t ∈ candidates g T x := Or.inr ⟨ht', hxt⟩
    exact (not_le_of_gt he) (csInf_le hb hmem)
  · intro hxt
    by_contra! he
    have hle := hm (hs hi) ht' he
    rcases hi with hcap | hhit
    · exact (not_le_of_gt ht.2) ((show first g T x = T from hcap).symm.trans_le he)
    · exact (not_le_of_gt hxt) (le_trans hhit.2 hle)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {α : ℝ} {R : Rate μ α} {T : ℝ}

def clock (R : Rate μ α) (T x : ℝ) (ω : Ω) : ℝ :=
  first (fun t => window R (t, ω)) T x

theorem clock_spec (hr : Regular R) (hT : 0 ≤ T) (x : ℝ) :
    ∀ᵐ ω ∂μ, clock R T x ω ∈ Icc 0 T ∧
      ∀ t ∈ Ico 0 T, (t < clock R T x ω ↔ window R (t, ω) < x) := by
  filter_upwards [hr.paths, window_strict hr] with ω hc hm
  exact first_spec hT x (intervalIntegral.continuousOn_primitive hc.integrableOn_Icc)
    (hm.monotoneOn.mono Icc_subset_Ici_self)

/-- Both integrability and the normalized moment identity follow from
a pathwise integral. Neither clock measurability nor the hitting-event
identity is an input. The sampling law is used only on the given window. -/
theorem clock_moment (hr : Regular R) (hT : 0 < T) (x p : ℝ)
    {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hs : ∀ᵐ t ∂κ, t ∈ Ico 0 T)
    (law : ∀ u ∈ Icc 0 T, κ.real (Iio u) = u ^ p / T ^ p) :
    Integrable (fun ω => clock R T x ω ^ p) μ ∧
    threshold (κ.prod μ) (window R) x = (∫ ω, clock R T x ω ^ p ∂μ) / T ^ p := by
  let f := fun z => if window R z < x then (1 : ℝ) else 0
  have hI : Integrable f (κ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt (window_measurable R) measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · exact ae_of_all _ fun z => by unfold f; split <;> simp
  have he : (fun ω => ∫ t, f (t, ω) ∂κ) =ᵐ[μ] (fun ω => clock R T x ω ^ p / T ^ p) := by
    filter_upwards [clock_spec hr hT.le x] with ω hω
    calc
      _ = ∫ t, if t < clock R T x ω then (1 : ℝ) else 0 ∂κ := by
        apply integral_congr_ae
        filter_upwards [hs] with t ht
        unfold f
        simp only [hω.2 t ht]
      _ = _ := (indicator_integral measurable_id measurable_const).trans (law _ hω.1)
  have hpow : T ^ p ≠ 0 := (Real.rpow_pos_of_pos hT p).ne'
  constructor
  · refine ((hI.integral_prod_right.congr he).mul_const (T ^ p)).congr ?_
    exact ae_of_all _ fun ω => div_mul_cancel₀ _ hpow
  · unfold threshold
    rw [← indicator_integral (window_measurable R) measurable_const,
      integral_prod_symm _ hI, ← integral_div]
    exact integral_congr_ae he

#print axioms first_spec
#print axioms clock_spec
#print axioms clock_moment

end

end GaussianClocks.FirstPassage
