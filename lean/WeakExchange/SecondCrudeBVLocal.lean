-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVFull
public import WeakExchange.GlueAverageDefectCells
public import WeakExchange.SparseKeepHot
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude.BV

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
open JointState
variable {L q m l T : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}
  {K : Cells .d3 L R w} {S O : Region .d3 L} {g : Wave .d3 L} {z : Sites .d3 L}

/-- Grid alignment gives an exact tiling even when the enlargement
wraps around the torus. -/
lemma tile_enlarged (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hd : q ∣ L) (z : Sites .d3 L) :
    (K.inside (enlarged .d3 L q z)).biUnion K.box = enlarged .d3 L q z := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ha).2 hx
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := Finset.mem_biUnion.mp hx
    have hu : x ∈ K.origins.biUnion K.box := by rw [K.origins_biUnion_univ]; simp
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hu
    have hsub := SparseKeepHot.box_subset_cube_of_meets K hk hoff hd ha
      (Finset.mem_filter.mp hc).1 ⟨x,Finset.mem_inter.mpr ⟨hxa,hxc⟩⟩
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,
      hsub.trans (Finset.subset_biUnion_of_mem (cube q) hc)⟩,hxa⟩

/-- Local version of the full-zone empty-cell accounting. The number of
inside cells is bounded by their volume because each has volume at least one. -/
lemma local_account (K : Cells .d3 L R w) (hr : 0 < R) (hw : 8 ≤ w) (hη : 0 ≤ η)
    {Y : Region .d3 L} (htile : (K.inside Y).biUnion K.box = Y)
    (p : Pair .d3 L) (hp : p.Ω = Finset.univ) (Ω : Region .d3 L) :
    p.localTrace Y + rhoStarConst .d3 * K.rawEmptyVolume η p Ω Y ≤
      (rhoStarConst .d3 + η) * vol .d3 R Y + K.rawBadCharge η p Ω Y := by
  have hdis : (K.inside Y : Set (Sites .d3 L)).PairwiseDisjoint K.box := by
    intro a ha b hb hne
    exact K.origins_pairwiseDisjoint (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne
  have htr : (∑ a ∈ K.inside Y, p.localTrace (K.box a)) = p.localTrace Y := by
    unfold Pair.localTrace
    rw [← Finset.sum_biUnion hdis, htile]
  have hv : (∑ a ∈ K.inside Y, vol .d3 R (K.box a)) = vol .d3 R Y := by
    simp only [vol, ← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdis, htile]
  have hcard : ((K.inside Y).card:ℝ) ≤ vol .d3 R Y := by
    have hh : R ≤ K.k := by nlinarith [K.size.1]
    rw [← hv]
    calc
      _ = ∑ _a ∈ K.inside Y, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
        rw [vol, Cells.box, GluePrice.card_cube_eq' (d := .d3) (Nat.le_of_dvd (NeZero.pos L) K.divides),
          Nat.cast_pow, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hr.le hh _
  have h := Finset.sum_le_sum (s := K.inside Y) fun a _ =>
    Defect.box_account K hr (by linarith) hη p hp Ω a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htr,
    ← Finset.mul_sum, ← Finset.mul_sum, hv, Finset.sum_const, nsmul_eq_mul] at h
  refine h.trans (add_le_add_left ?_ _)
  rw [add_mul, mul_comm η]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hcard hη) _

end WeakExchange.SecondCrude.BV
