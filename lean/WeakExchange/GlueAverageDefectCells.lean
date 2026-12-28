-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectBase
import Mathlib

/-! # Empty and bad cells in the untruncated full-zone measurement -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open scoped Classical
open Outside

lemma full_trace (hR : 0 < R) (hη : 0 ≤ η) {p : Pair .d3 L} (hp : p.Ω = Finset.univ)
    {A B Ω : Region .d3 L} (ha : A ⊆ B) (hb : untruncFull R η Ω p B) :
    p.localTrace A ≤ rhoStarConst .d3 * vol .d3 R A + η := by
  have hu : p.full R η B := ⟨by
    rw [hp,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ B)]
    simpa using hη,hb.2⟩
  have h := (abs_le.mp (p.full_cell_gamma_sub_rhoStar_abs_le hR ha hu
    (g := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl))).2
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [div_mul_eq_mul_div,mul_div_assoc] at h
  exact (sub_le_iff_le_add'.mp h)

lemma box_account (K : Cells .d3 L R w) (hR : 0 < R) (hw : 0 < w) (hη : 0 ≤ η)
    (p : Pair .d3 L) (hp : p.Ω = Finset.univ) (Ω : Region .d3 L) (z : Sites .d3 L) :
    p.localTrace (K.box z) +
      rhoStarConst .d3 * (if untruncEmpty R η Ω p (K.large z)
        then vol .d3 R (K.box z) else 0) ≤
    rhoStarConst .d3 * vol .d3 R (K.box z) + η +
      (if untruncBad R η Ω p (K.large z) then 1 + p.localTrace (K.large z) else 0) := by
  have hsub := K.box_subset_large hR hw z
  have hle := p.localTrace_mono hsub
  by_cases he : untruncEmpty R η Ω p (K.large z)
  · rw [ite_eq_left he,ite_eq_right (show ¬ untruncBad R η Ω p (K.large z) from fun h => h.2 he)]
    linarith [he.2]
  rw [ite_eq_right he,mul_zero,add_zero]
  by_cases hf : untruncFull R η Ω p (K.large z)
  · rw [ite_eq_right (show ¬ untruncBad R η Ω p (K.large z) from fun h => h.1 hf),add_zero]
    exact full_trace hR hη hp hsub hf
  rw [ite_eq_left (show untruncBad R η Ω p (K.large z) from ⟨hf,he⟩)]
  have h0 : 0 ≤ rhoStarConst .d3 * vol .d3 R (K.box z) :=
    mul_nonneg (Sec1.rhoStarConst_pos _).le (by unfold vol; positivity)
  linarith

lemma inside_all (K : Cells .d3 L R w) : K.inside Finset.univ = K.origins := by
  simp [Cells.inside]

lemma vol_boxes (K : Cells .d3 L R w) :
    (∑ z ∈ K.origins, vol .d3 R (K.box z)) = vol .d3 R (Finset.univ : Region .d3 L) := by
  simp only [vol,← Finset.sum_div,← Nat.cast_sum,
    ← Finset.card_biUnion K.origins_pairwiseDisjoint,K.origins_biUnion_univ]

lemma boxes_le (K : Cells .d3 L R w) (hR : 0 < R) (hw : 8 ≤ w) :
    (K.origins.card : ℝ) ≤ vol .d3 R (Finset.univ : Region .d3 L) := by
  have hh : R ≤ K.k := by nlinarith [K.size.1]
  rw [← vol_boxes K]
  calc
    _ = ∑ _ ∈ K.origins, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun z _ => by
      rw [vol,Cells.box,card_cube_eq' (d := .d3) (Nat.le_of_dvd (NeZero.pos L) K.divides),
        Nat.cast_pow,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ hR.le hh _

/-- A full cell permits at most η excess holes, an empty cell at most η
holes in all. Bad cells are paid by their actual local trace. -/
theorem empty_account (K : Cells .d3 L R w) (hR : 0 < R) (hw : 8 ≤ w) (hη : 0 ≤ η)
    (p : Pair .d3 L) (hp : p.Ω = Finset.univ) (Ω : Region .d3 L) :
    p.localTrace Finset.univ + rhoStarConst .d3 * untruncEmptyVolume K η Ω p Finset.univ ≤
    (rhoStarConst .d3 + η) * vol .d3 R (Finset.univ : Region .d3 L) +
      untruncBadCharge K η Ω p Finset.univ := by
  have h := Finset.sum_le_sum (s := K.origins) fun z _ =>
    box_account K hR (by linarith) hη p hp Ω z
  have htr : (∑ z ∈ K.origins, p.localTrace (K.box z)) = p.localTrace Finset.univ :=
    (K.sum_univ_eq_sum_origins _).symm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,htr,
    ← Finset.mul_sum,← Finset.mul_sum,vol_boxes,Finset.sum_const,nsmul_eq_mul] at h
  rw [untruncEmptyVolume,untruncBadCharge,inside_all]
  refine h.trans (add_le_add_left ?_ _)
  rw [add_mul,mul_comm η]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (boxes_le K hR hw) hη) _

/-- Every small cell is charged in at least one enlarged observation. -/
lemma cover_inside (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hR : 0 < R) (hs : w ≤ 3*((q:ℝ)/R)) :
    K.origins ⊆ (corners .d3 L q).biUnion (fun a => K.inside (enlarged .d3 L q a)) := by
  intro z hz
  have hm : z ∈ K.box z := by simp [Cells.box,cube,K.pos]
  have hn : ∃ a ∈ corners .d3 L q, D.χ a z ≠ 0 := by
    by_contra! he
    have hh := D.partition z
    rw [Finset.sum_eq_zero (fun a ha => by simp [he a ha])] at hh
    exact zero_ne_one hh
  obtain ⟨a,ha,hχ⟩ := hn
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr
    ⟨hz,K.box_subset_enlarged_of_chi_ne_zero D ha hR hs hm hχ⟩⟩

lemma bad_cover (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hR : 0 < R) (hs : w ≤ 3*((q:ℝ)/R)) (W : Window) (η C₂ : ℝ) (p : Pair .d3 L) :
    K.badCharge η p Finset.univ ≤ ∑ a ∈ corners .d3 L q, K.charge W η C₂ q p a := by
  let F (z) := if p.bad R η (K.large z) then 1 + p.localTrace (K.large z) else 0
  have hn (z) : 0 ≤ F z := by
    unfold F
    split <;> [exact add_nonneg zero_le_one (p.localTrace_nonneg _); exact le_rfl]
  rw [Cells.badCharge,inside_all]
  let B := fun a => K.inside (enlarged .d3 L q a)
  calc
    _ ≤ ∑ z ∈ (corners .d3 L q).biUnion B, F z :=
      Finset.sum_le_sum_of_subset_of_nonneg (cover_inside D K hR hs) (fun i _ _ => hn i)
    _ ≤ ∑ a ∈ corners .d3 L q, ∑ z ∈ B a, F z := by
      suffices ∀ A : Region .d3 L, ∑ z ∈ A.biUnion B, F z ≤ ∑ a ∈ A, ∑ z ∈ B a, F z from this _
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [Finset.biUnion_insert,Finset.sum_insert ha]
        exact (le_add_of_nonneg_right
          (Finset.sum_nonneg (s := B a ∩ A.biUnion B) fun z _ => hn z)).trans
          ((Finset.sum_union_inter (s₁ := B a) (s₂ := A.biUnion B) (f := F)).trans_le
            (add_le_add_right ih _))
    _ ≤ _ := Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (le_max_left _ _)

end WeakExchange.GlueAverage.Defect
