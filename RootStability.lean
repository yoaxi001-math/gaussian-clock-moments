import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
Simple roots on one period, used after (6.6).  The parameter filter can
represent the successive translated periods.  No periodicity or Fourier
assumptions are needed for the stability result itself.
-/

open Set Filter Topology
namespace GaussianClocks.Stability

def zeros (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {x | x ∈ Icc a b ∧ f x = 0}

def Straddles (s t : ℝ) : Prop := (s < 0 ∧ 0 < t) ∨ (t < 0 ∧ 0 < s)

def Approaches {ι : Type*} (L : Filter ι) (g : ι → ℝ → ℝ)
    (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ x ∈ D, |g i x - f x| < ε

variable {a b : ℝ} {f : ℝ → ℝ}

/-- A simple interior root of a continuously differentiable profile has
a closed bracket with opposite endpoint signs and no stationary point. -/
theorem bracket {x : ℝ} (hx : x ∈ Ioo a b) (hzero : f x = 0)
    (hc : ContinuousOn f (Icc a b)) (hd : ContinuousAt (deriv f) x)
    (hs : deriv f x ≠ 0) :
    ∃ l r : ℝ, x ∈ Ioo l r ∧ Icc l r ⊆ Ioo a b ∧
      Straddles (f l) (f r) ∧ ∀ y ∈ Icc l r, deriv f y ≠ 0 := by
  have hsign : {y | deriv f x * deriv f y > 0} ∈ 𝓝 x :=
    (continuousAt_const.mul hd).preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr hs))
  obtain ⟨c, d, hcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) hsign)
  obtain ⟨l, hcl, hl⟩ := exists_between hcd.1
  obtain ⟨r, hr, hrd⟩ := exists_between hcd.2
  have hbox := (Icc_subset_Ioo hcl hrd).trans hsub
  have hdom : Icc l r ⊆ Ioo a b := fun _ h => (hbox h).1
  have hp : ∀ y ∈ Icc l r, 0 < deriv f x * deriv f y := fun _ h => (hbox h).2
  refine ⟨l, r, ⟨hl, hr⟩, hdom, ?_, fun y hy h => ?_⟩
  · have con := hc.mono (hdom.trans Ioo_subset_Icc_self)
    have lx : l ∈ Icc l r := ⟨le_rfl, (hl.trans hr).le⟩
    have rx : r ∈ Icc l r := ⟨(hl.trans hr).le, le_rfl⟩
    have xx : x ∈ Icc l r := ⟨hl.le, hr.le⟩
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have anti : StrictAntiOn f (Icc l r) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc l r) con ?_
        intro y hy
        exact (mul_pos_iff.mp (hp y (interior_subset hy))).resolve_left
          (fun h => (not_le_of_gt hneg) h.1.le) |>.2
      exact Or.inr ⟨by simpa only [hzero] using anti xx rx hr,
        by simpa only [hzero] using anti lx xx hl⟩
    · have mono : StrictMonoOn f (Icc l r) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc l r) con ?_
        intro y hy
        exact (mul_pos_iff.mp (hp y (interior_subset hy))).resolve_right
          (fun h => (not_le_of_gt hpos) h.1.le) |>.2
      exact Or.inl ⟨by simpa only [hzero] using mono lx xx hl,
        by simpa only [hzero] using mono xx rx hr⟩
  · exact (hp y hy).ne' (by rw [h, mul_zero])

/-- Two distinct roots with overlapping stationary-point-free
brackets would violate Rolle's theorem. -/
theorem overlap {x y l r p q u : ℝ} (hc : ContinuousOn f (Icc a b))
    (hx : x ∈ zeros f a b) (hy : y ∈ zeros f a b)
    (xl : x ∈ Icc l r) (yp : y ∈ Icc p q)
    (ul : u ∈ Icc l r) (up : u ∈ Icc p q)
    (dl : ∀ t ∈ Icc l r, deriv f t ≠ 0)
    (dp : ∀ t ∈ Icc p q, deriv f t ≠ 0) : x = y := by
  have h : ∀ t ∈ Ioo (min x y) (max x y), deriv f t ≠ 0 := by
    intro t ht
    rcases le_total x y with he | he
    · rw [min_eq_left he, max_eq_right he] at ht
      exact (le_total t u).elim (fun htu => dl t ⟨xl.1.trans ht.1.le, htu.trans ul.2⟩)
        (fun hut => dp t ⟨up.1.trans hut, ht.2.le.trans yp.2⟩)
    · rw [min_eq_right he, max_eq_left he] at ht
      exact (le_total t u).elim (fun htu => dp t ⟨yp.1.trans ht.1.le, htu.trans up.2⟩)
        (fun hut => dl t ⟨ul.1.trans hut, ht.2.le.trans xl.2⟩)
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [min_eq_left hxy.le, max_eq_right hxy.le] at h
    obtain ⟨t, ht, hz⟩ := exists_deriv_eq_zero hxy
      (hc.mono (Icc_subset_Icc hx.1.1 hy.1.2)) (hx.2.trans hy.2.symm)
    exact (h t ht hz).elim
  · exact hxy
  · rw [min_eq_right hxy.le, max_eq_left hxy.le] at h
    obtain ⟨t, ht, hz⟩ := exists_deriv_eq_zero hxy
      (hc.mono (Icc_subset_Icc hy.1.1 hx.1.2)) (hy.2.trans hx.2.symm)
    exact (h t ht hz).elim

variable {ι : Type*} {L : Filter ι} {g : ι → ℝ → ℝ} {D : Set ℝ}

theorem away {K : Set ℝ} (hK : IsCompact K) (hKD : K ⊆ D)
    (hc : ContinuousOn f K) (hne : ∀ x ∈ K, f x ≠ 0) (hu : Approaches L g f D) :
    ∀ᶠ i in L, ∀ x ∈ K, g i x ≠ 0 := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact Eventually.of_forall fun _ x hx => (h ▸ hx : x ∈ (∅ : Set ℝ)).elim
  obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn h hc.abs
  refine (hu |f c| (abs_pos.mpr (hne c hcK))).mono ?_
  intro i hi x hx hz
  have hx' := hi x (hKD hx)
  rw [hz, zero_sub, abs_neg] at hx'
  exact (not_lt_of_ge (hmin hx)) hx'

theorem eventually_straddles {l r : ℝ} (hl : l ∈ D) (hr : r ∈ D)
    (hs : Straddles (f l) (f r)) (hu : Approaches L g f D) :
    ∀ᶠ i in L, Straddles (g i l) (g i r) := by
  have aux : ∀ x ∈ D, ∀ y ∈ D, f x < 0 → 0 < f y →
      ∀ᶠ i in L, g i x < 0 ∧ 0 < g i y := by
    intro x hx y hy neg pos
    refine ((hu (-f x) (neg_pos.mpr neg)).and (hu (f y) pos)).mono ?_
    intro i h
    have h₁ := (abs_lt.mp (h.1 x hx)).2
    have h₂ := (abs_lt.mp (h.2 y hy)).1
    constructor <;> linarith
  rcases hs with h | h
  · exact (aux l hl r hr h.1 h.2).mono fun _ hi => Or.inl hi
  · exact (aux r hr l hl h.1 h.2).mono fun _ hi => Or.inr hi

theorem one_root {l r : ℝ} (hlr : l < r) (hc : ContinuousOn f (Icc l r))
    (hs : Straddles (f l) (f r)) (hd : ∀ y ∈ Icc l r, deriv f y ≠ 0) :
    ∃! x, x ∈ zeros f l r := by
  have hex : (0 : ℝ) ∈ f '' Icc l r := by
    rcases hs with h | h
    · exact intermediate_value_Icc hlr.le hc ⟨h.1.le, h.2.le⟩
    · exact intermediate_value_Icc' hlr.le hc ⟨h.1.le, h.2.le⟩
  obtain ⟨x, hx, hz⟩ := hex
  refine ⟨x, ⟨hx,hz⟩, ?_⟩
  intro y hy
  exact overlap hc hy ⟨hx,hz⟩ hy.1 hx hx hx hd hd

/-- An arbitrary family converging uniformly in value and first derivative
has a simple root for each simple root of the profile and no others.
The finite set of profile roots can be empty. -/
theorem stable_zeros (hc : ContinuousOn f (Icc a b))
    (hd : ContinuousOn (deriv f) (Icc a b))
    (hfin : (zeros f a b).Finite)
    (hs : ∀ x ∈ zeros f a b, x ∈ Ioo a b ∧ deriv f x ≠ 0)
    (cg : ∀ᶠ i in L, ContinuousOn (g i) (Icc a b))
    (hu : Approaches L g f (Icc a b))
    (hdu : Approaches L (fun i => deriv (g i)) (deriv f) (Icc a b)) :
    ∀ᶠ i in L, (zeros (g i) a b).Finite ∧
      (zeros (g i) a b).ncard = (zeros f a b).ncard ∧
      ∀ x ∈ zeros (g i) a b, x ∈ Ioo a b ∧ deriv (g i) x ≠ 0 := by
  classical
  let Z := ↥(zeros f a b)
  letI : Fintype Z := hfin.fintype
  have hB : ∀ x : Z, ∃ l r : ℝ, (x : ℝ) ∈ Ioo l r ∧ Icc l r ⊆ Ioo a b ∧
      Straddles (f l) (f r) ∧ ∀ y ∈ Icc l r, deriv f y ≠ 0 := by
    intro x
    have hx := hs x x.property
    exact bracket hx.1 x.property.2 hc
      (hd.continuousAt (Icc_mem_nhds hx.1.1 hx.1.2)) hx.2
  choose l r H using hB
  have leq (x : Z) : l x < r x := (H x).1.1.trans (H x).1.2
  have hbox (x : Z) : Icc (l x) (r x) ⊆ Icc a b :=
    (H x).2.1.trans Ioo_subset_Icc_self
  let K := Icc a b \ ⋃ x : Z, Ioo (l x) (r x)
  have hK : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  have Ks : K ⊆ Icc a b := diff_subset
  have noK : ∀ t ∈ K, f t ≠ 0 := by
    intro t ht hzero
    let x : Z := ⟨t, ht.1, hzero⟩
    exact ht.2 (mem_iUnion.mpr ⟨x, (H x).1⟩)
  have ext := away hK Ks (hc.mono Ks) noK hu
  have loc : ∀ᶠ i in L, ∀ x : Z,
      Straddles (g i (l x)) (g i (r x)) ∧
      ∀ y ∈ Icc (l x) (r x), deriv (g i) y ≠ 0 := by
    apply eventually_all.mpr
    intro x
    exact (eventually_straddles (hbox x ⟨le_rfl, (leq x).le⟩)
      (hbox x ⟨(leq x).le, le_rfl⟩) (H x).2.2.1 hu).and
      (away isCompact_Icc (hbox x) (hd.mono (hbox x)) (H x).2.2.2 hdu)
  refine (cg.and (ext.and loc)).mono ?_
  intro i h
  have single (x : Z) := one_root (leq x) (h.1.mono (hbox x))
    (h.2.2 x).1 (h.2.2 x).2
  have Hsingle : ∀ x : Z, ∃ t, t ∈ zeros (g i) (l x) (r x) ∧
      ∀ y ∈ zeros (g i) (l x) (r x), y = t := single
  choose z hz uniq using Hsingle
  have hinj : Function.Injective z := by
    intro x y hxy
    apply Subtype.ext
    exact overlap hc x.property y.property (Ioo_subset_Icc_self (H x).1)
      (Ioo_subset_Icc_self (H y).1) (hz x).1
      (by rw [hxy]; exact (hz y).1) (H x).2.2.2 (H y).2.2.2
  have cover : ∀ t ∈ zeros (g i) a b, ∃ x : Z, t ∈ Icc (l x) (r x) := by
    intro t ht
    have hin : t ∈ ⋃ x : Z, Ioo (l x) (r x) := by
      by_contra hnot
      exact h.2.1 t ⟨ht.1,hnot⟩ ht.2
    obtain ⟨x, hx⟩ := mem_iUnion.mp hin
    exact ⟨x, Ioo_subset_Icc_self hx⟩
  have eq : zeros (g i) a b = range z := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx⟩ := cover t ht
      exact ⟨x, (uniq x t ⟨hx, ht.2⟩).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨hbox x (hz x).1,(hz x).2⟩
  refine ⟨eq.symm ▸ finite_range z, ?_, ?_⟩
  · rw [eq, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ]
    rfl
  · intro t ht
    obtain ⟨x,hx⟩ := cover t ht
    exact ⟨(H x).2.1 hx, (h.2.2 x).2 t hx⟩

#print axioms stable_zeros

end GaussianClocks.Stability
