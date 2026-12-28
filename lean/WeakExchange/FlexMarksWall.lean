-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from FixedMarksPointwise and FixedMarksWall for rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexCells
public import WeakExchange.FixedMarksWall
import all WeakExchange.FixedMarksWall
import Mathlib

/-! # A wall-touching singlet bound for each translation of the rectangular mesh

The estimates for transporting a hole along a line and the singlet loop bounds
are independent of the partition. We use those estimates from the original
modules and count wall contacts using separation on the present mesh.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex.Marks

open WeakExchange.FixedMarks
open WeakExchange.Outside WeakExchange.FixedShift WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable [Mesh]

/-- Indicator weight (`0`, `1`, or `2`) that site `x` touches a cell wall in direction `a`. -/
def wallTouchWt {L : ℕ} [NeZero L] (l : ℕ) (v : Sites .d3 L) (a : Fin Dim.d3.toNat)
    (x : Sites .d3 L) : ℝ :=
  (if cellIdx l v x = cellIdx l v (x + (Pi.single a 1 : Sites .d3 L)) then 0 else 1) +
  (if cellIdx l v (x - (Pi.single a 1 : Sites .d3 L)) =
      cellIdx l v (x - (Pi.single a 1 : Sites .d3 L) + (Pi.single a 1 : Sites .d3 L))
    then 0 else 1)

lemma wallTouchWt_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : Sites .d3 L)
    (a : Fin Dim.d3.toNat) (x : Sites .d3 L) : 0 ≤ wallTouchWt l v a x := by
  unfold wallTouchWt
  split_ifs <;> norm_num

/-! ### Wall separation along coordinate lines -/

section WallSeparation

private lemma sum_wallIndicator_shifts_le_one {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (v z : Sites .d3 L) (a : Fin Dim.d3.toNat) :
    ∑ m ∈ Finset.range l,
      (if cellIdx l v (z - stepVec a m) =
          cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L))
        then (0 : ℝ) else 1) ≤ 1 := by
  let S := (Finset.range l).filter fun m : ℕ =>
    cellIdx l v (z - stepVec a m) ≠
      cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L))
  have hsum :
      (∑ m ∈ Finset.range l,
        if cellIdx l v (z - stepVec a m) =
            cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L))
          then (0 : ℝ) else 1) = (S.card : ℝ) := by
    dsimp only [S]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : cellIdx l v (z - stepVec a m) =
        cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L)) <;> simp [h]
  rw [hsum]
  suffices hcard : S.card ≤ 1 by exact_mod_cast hcard
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
  have hlt₁ : m₁ < l := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
  have hlt₂ : m₂ < l := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
  have hw₁ := (Finset.mem_filter.mp hm₁).2
  have hw₂ := (Finset.mem_filter.mp hm₂).2
  have key : ∀ {p q : ℕ}, p ≤ q → q < l →
      cellIdx l v (z - stepVec a p) ≠
        cellIdx l v (z - stepVec a p + (Pi.single a 1 : Sites .d3 L)) →
      cellIdx l v (z - stepVec a q) ≠
        cellIdx l v (z - stepVec a q + (Pi.single a 1 : Sites .d3 L)) →
      p = q := by
    intro p q hpq hql hp hq
    let i : ℕ := q - p
    have hil : i < l := by dsimp [i]; omega
    have hshift : (z - stepVec a q) + (i : ZMod L) • (Pi.single a 1 : Sites .d3 L) =
        z - stepVec a p := by
      have hqi : p + i = q := by dsimp [i]; omega
      unfold stepVec
      rw [← hqi, Nat.cast_add, add_smul]
      abel
    have hzero := wall_separated l hl h2l v (z - stepVec a q) a i hil hq
      (by rwa [hshift])
    have ha_coord := congrFun hzero a
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at ha_coord
    have hiL : i < L := by omega
    have hval := congrArg ZMod.val ha_coord
    rw [ZMod.val_natCast_of_lt hiL, ZMod.val_zero] at hval
    omega
  rcases le_total m₁ m₂ with hle | hle
  · exact key hle hlt₂ hw₁ hw₂
  · exact (key hle hlt₁ hw₂ hw₁).symm

private lemma sum_wallTouchWt_shifts_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (v z : Sites .d3 L) (a : Fin Dim.d3.toNat) :
    ∑ m ∈ Finset.range l, wallTouchWt l v a (z - stepVec a m) ≤ 2 := by
  unfold wallTouchWt
  rw [Finset.sum_add_distrib]
  have h1 := sum_wallIndicator_shifts_le_one hl h2l v z a
  have h2_eq :
      (∑ m ∈ Finset.range l,
        if cellIdx l v (z - stepVec a m - (Pi.single a 1 : Sites .d3 L)) =
            cellIdx l v
              (z - stepVec a m - (Pi.single a 1 : Sites .d3 L) + (Pi.single a 1 : Sites .d3 L))
          then (0 : ℝ) else 1) =
      ∑ m ∈ Finset.range l,
        if cellIdx l v ((z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m) =
            cellIdx l v
              ((z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m + (Pi.single a 1 : Sites .d3 L))
          then (0 : ℝ) else 1 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : z - stepVec a m - (Pi.single a 1 : Sites .d3 L) =
        (z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m := by abel
    rw [he]
  rw [h2_eq]
  have h2 := sum_wallIndicator_shifts_le_one hl h2l v (z - (Pi.single a 1 : Sites .d3 L)) a
  linarith

private lemma sum_wallTouchWt_succ_shifts_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (v z : Sites .d3 L) (a : Fin Dim.d3.toNat) :
    ∑ m ∈ Finset.range l, wallTouchWt l v a (z - stepVec a (m + 1)) ≤ 2 := by
  have heq : (∑ m ∈ Finset.range l, wallTouchWt l v a (z - stepVec a (m + 1))) =
      ∑ m ∈ Finset.range l, wallTouchWt l v a ((z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : z - stepVec a (m + 1) = (z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m := by
      rw [stepVec_succ]; abel
    rw [he]
  rw [heq]
  exact sum_wallTouchWt_shifts_le hl h2l v (z - (Pi.single a 1 : Sites .d3 L)) a

end WallSeparation

/-! ### Full wall-touching tail estimate at every shift `v` -/

section WallTailEstimate

private lemma sum_wallTouch_step_weightedOrdCost_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (hL2 : 2 ≤ L) {R : ℝ} (hR : 0 < R)
    (v : Sites .d3 L) (a : Fin Dim.d3.toNat) {n : ℕ} (hn : n ≤ l)
    (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ x : Sites .d3 L, wallTouchWt l v a x *
      ∑ k ∈ Finset.range n,
        weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) ≤
      (2 / R ^ 2) * weightedKinetic .d3 R ϕ g := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hshift : ∀ k ∈ Finset.range n,
      (∑ x : Sites .d3 L, wallTouchWt l v a x *
        weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) =
      ∑ z : Sites .d3 L, wallTouchWt l v a (z - stepVec a k) *
        weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g := by
    intro k _
    refine (Equiv.sum_comp (Equiv.subRight (stepVec a k))
      (fun x => wallTouchWt l v a x *
        weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g)).symm.trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.subRight_apply]
    have e1 : z - stepVec a k + stepVec a k = z := sub_add_cancel z _
    have e2 : z - stepVec a k + stepVec a (k + 1) = z + Pi.single a 1 := by
      rw [stepVec_succ, ← add_assoc, sub_add_cancel]
    rw [e1, e2]
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
  have hpt : ∀ z : Sites .d3 L,
      (∑ k ∈ Finset.range n, wallTouchWt l v a (z - stepVec a k) *
        weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g) ≤
      2 * weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g := by
    intro z
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (weightedOrdCost_nonneg ..)
    calc
      (∑ k ∈ Finset.range n, wallTouchWt l v a (z - stepVec a k)) ≤
          ∑ k ∈ Finset.range l, wallTouchWt l v a (z - stepVec a k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun k _ _ => wallTouchWt_nonneg l v a _)
      _ ≤ 2 := sum_wallTouchWt_shifts_le hl h2l v z a
  have hedge : (∑ z : Sites .d3 L, weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g) ≤
      (1 / R ^ 2) * weightedKinetic .d3 R ϕ g := by
    let f_e : Sites .d3 L → Sites .d3 L × Sites .d3 L := fun z => (z, z + Pi.single a 1)
    have hsub : Finset.univ.image f_e ⊆ bonds .d3 L Finset.univ := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨z, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, adj_add_single hL2 a z⟩
    have h1 : (∑ z : Sites .d3 L, weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g) ≤
        ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
      rw [← Finset.sum_image (f := fun e : Sites .d3 L × Sites .d3 L =>
        weightedOrdCost (stdSign _) ϕ e.1 e.2 g)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => weightedOrdCost_nonneg ..
    unfold weightedKinetic
    have heq : (1 / R ^ 2) * (R ^ 2 * ∑ e ∈ bonds .d3 L Finset.univ,
        weightedOrdCost (stdSign _) ϕ e.1 e.2 g) =
        ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
      field_simp [hR.ne']
    linarith
  refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
  rw [← Finset.mul_sum]
  have hm := mul_le_mul_of_nonneg_left hedge (by norm_num : (0 : ℝ) ≤ 2)
  have hm_eq : 2 * (1 / R ^ 2 * weightedKinetic .d3 R ϕ g) =
      (2 / R ^ 2) * weightedKinetic .d3 R ϕ g := by ring
  linarith

private lemma sum_wallTouch_step_occ_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L)
    (A : Region .d3 L) {r : ℝ} (hr : ((l : ℕ) : ℝ) ≤ r)
    (v : Sites .d3 L) (a : Fin Dim.d3.toNat) {n : ℕ} (hn : n ≤ l)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ x : Sites .d3 L,
      if x ∈ A then
        wallTouchWt l v a x * ∑ k ∈ Finset.range n, siteOccupation (x + stepVec a (k + 1)) g
      else 0) ≤
      2 * occupation .d3 (thicken .d3 r A) g := by
  have hrew : ∀ x : Sites .d3 L,
      (if x ∈ A then
        wallTouchWt l v a x * ∑ k ∈ Finset.range n, siteOccupation (x + stepVec a (k + 1)) g
       else 0) =
      ∑ k ∈ Finset.range n,
        (if x ∈ A then wallTouchWt l v a x else 0) * siteOccupation (x + stepVec a (k + 1)) g := by
    intro x; by_cases hx : x ∈ A <;> simp [hx, Finset.mul_sum]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hshift : ∀ k ∈ Finset.range n,
      (∑ x : Sites .d3 L,
        (if x ∈ A then wallTouchWt l v a x else 0) * siteOccupation (x + stepVec a (k + 1)) g) ≤
      ∑ z : Sites .d3 L,
        (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (k + 1)) else 0) *
          siteOccupation z g := by
    intro k hk
    have hkl : k + 1 ≤ l := by
      have := Finset.mem_range.mp hk; omega
    calc
      (∑ x : Sites .d3 L,
          (if x ∈ A then wallTouchWt l v a x else 0) * siteOccupation (x + stepVec a (k + 1)) g) =
        ∑ z : Sites .d3 L,
          (if z - stepVec a (k + 1) ∈ A then wallTouchWt l v a (z - stepVec a (k + 1)) else 0) *
            siteOccupation z g := by
        refine (Equiv.sum_comp (Equiv.subRight (stepVec a (k + 1)))
          (fun x => (if x ∈ A then wallTouchWt l v a x else 0) *
            siteOccupation (x + stepVec a (k + 1)) g)).symm.trans ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Equiv.subRight_apply, sub_add_cancel]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (siteOccupation_nonneg z g)
        by_cases hxA : z - stepVec a (k + 1) ∈ A
        · have hz_th : z ∈ thicken .d3 r A := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, z - stepVec a (k + 1), hxA, ?_⟩
            have hd : torusMaxDist ((z - stepVec a (k + 1)) + stepVec a (k + 1))
                (z - stepVec a (k + 1)) ≤ k + 1 :=
              torusMaxDist_add_stepVec_le a (z - stepVec a (k + 1)) (k + 1)
            rw [sub_add_cancel] at hd
            have hd_r : (torusMaxDist z (z - stepVec a (k + 1)) : ℝ) ≤ (l : ℝ) := by
              exact_mod_cast (hd.trans hkl)
            exact hd_r.trans hr
          rw [ite_eq_left hxA, ite_eq_left hz_th]
        · rw [ite_eq_right hxA]
          by_cases hz : z ∈ thicken .d3 r A <;> simp [hz, wallTouchWt_nonneg]
  refine (Finset.sum_le_sum hshift).trans ?_
  rw [Finset.sum_comm]
  have hpt : ∀ z : Sites .d3 L,
      (∑ k ∈ Finset.range n,
        (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (k + 1)) else 0) *
          siteOccupation z g) ≤
      2 * (if z ∈ thicken .d3 r A then siteOccupation z g else 0) := by
    intro z
    by_cases hz : z ∈ thicken .d3 r A
    · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (siteOccupation_nonneg z g)
      calc
        (∑ k ∈ Finset.range n, wallTouchWt l v a (z - stepVec a (k + 1))) ≤
            ∑ k ∈ Finset.range l, wallTouchWt l v a (z - stepVec a (k + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            (fun k _ _ => wallTouchWt_nonneg l v a _)
        _ ≤ 2 := sum_wallTouchWt_succ_shifts_le hl h2l v z a
    · simp [hz]
  refine (Finset.sum_le_sum fun z _ => hpt z).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    sum_siteOccupation_eq (thicken .d3 r A) g]

/-- **Fixed-shift wall-touching singlet tail bound:**
At **every** shift `v`, the `(8 / (κ² l⁵))`-weighted wall-touching ball-singlet sum gains the
full `1 / l` factor without averaging over `v`, giving `O(κ⁻² l²)` times `(1 / R²) weightedKinetic`
plus `lip² occupation`. -/
theorem wallTouch_nearBallSinglets_le {L l : ℕ} [NeZero L]
    (hl : 5 ≤ l) (hL : 360 * l + 10 ≤ L)
    {κ : ℝ} (hκ : 0 < κ)
    (v : Sites .d3 L) (A : Region .d3 L) {r R lip : ℝ}
    (hr : ((5 * l + 3 : ℕ) : ℝ) ≤ r) (hR : 0 < R) (hlip0 : 0 ≤ lip)
    (ϕ : Sites .d3 L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
      ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
        wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) ≤
      (wallTailConst / κ ^ 2) * (l : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
  have hl1 : 1 ≤ l := by omega
  have h2l : 2 * l ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hr_l : (l : ℝ) ≤ r := le_trans (by exact_mod_cast (show l ≤ 5 * l + 3 by omega)) hr
  let E : ℝ := (1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
    lip ^ 2 * occupation .d3 (thicken .d3 r A) g
  have hE : 0 ≤ E := by
    have := weightedKinetic_nonneg (d := .d3) R ϕ g
    have := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
    positivity
  let Hi : Sites .d3 L → Prop := fun x => 2 * (l : ℝ) * lip < |ϕ x|
  let Lo : Sites .d3 L → Prop := fun x => ϕ x ≠ 0 ∧ ¬Hi x
  let _ : DecidablePred Hi := Classical.decPred Hi
  let _ : DecidablePred Lo := Classical.decPred Lo
  -- Bound for a single direction `a`
  have hdir : ∀ a : Fin Dim.d3.toNat,
      (∑ x : Sites .d3 L, wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g)) ≤
        (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
          (l : ℝ) ^ 7 * E := by
    intro a
    have hsplit : ∀ x : Sites .d3 L,
        wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) =
          (if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) +
          (if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) := by
      intro x
      by_cases h0 : ϕ x = 0
      · have hnHi : ¬Hi x := by
          dsimp only [Hi]; rw [h0, abs_zero]
          exact not_lt_of_ge (by positivity)
        have hnLo : ¬Lo x := fun h => h.1 h0
        rw [ite_eq_right hnLo, ite_eq_right hnHi]
        simp [h0]
      · by_cases hH : Hi x
        · have hnLo : ¬Lo x := fun h => h.2 hH
          rw [ite_eq_right hnLo, ite_eq_left hH, zero_add]
        · have hL_x : Lo x := ⟨h0, hH⟩
          rw [ite_eq_left hL_x, ite_eq_right hH, add_zero]
    rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib]
    -- Part A: Low-cutoff sites `Lo x`
    have hLo_bound :
        (∑ x : Sites .d3 L,
          if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
        (9 ^ 6 * 36) * (l : ℝ) ^ 7 * E := by
      have hLo_occ_m : ∀ m ∈ Finset.range l,
          (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
          18 * (l : ℝ) ^ 2 * lip ^ 2 *
            (∑ z : Sites .d3 L,
              (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                siteOccupation z g) +
          (8 * (l : ℝ) / R ^ 2) * weightedKinetic .d3 R ϕ g := by
        intro m hm
        have hml : m + 1 ≤ l := by have := Finset.mem_range.mp hm; omega
        have hml_r : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
        have hpt_x : ∀ x : Sites .d3 L,
            (if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
              18 * (l : ℝ) ^ 2 * lip ^ 2 *
                ((if x ∈ A then wallTouchWt l v a x else 0) *
                  siteOccupation (x + stepVec a (m + 1)) g) +
              4 * (l : ℝ) *
                (wallTouchWt l v a x *
                  ∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) := by
          intro x
          have hw_nn := wallTouchWt_nonneg l v a x
          by_cases hLx : Lo x
          · have hxA : x ∈ A := hsupp x hLx.1
            rw [ite_eq_left hLx, ite_eq_left hxA]
            have htr := phi_sq_siteOccupation_walk_le (stdSign _) ϕ g x (lineWalk a x (m + 1))
            rw [lineWalk_last, lineWalk_length, lineWalk_weightedPathCost] at htr
            have hphi_y : ϕ (x + stepVec a (m + 1)) ^ 2 ≤ 9 * (l : ℝ) ^ 2 * lip ^ 2 := by
              have hx_le : |ϕ x| ≤ 2 * (l : ℝ) * lip := le_of_not_gt hLx.2
              have hstep_lip := (lip_stepVec_le hL2 ϕ hlip0 hlip a (m + 1) x).trans
                (mul_le_mul_of_nonneg_right hml_r hlip0)
              have hy_abs : |ϕ (x + stepVec a (m + 1))| ≤ 3 * (l : ℝ) * lip := by
                have h1 : |ϕ (x + stepVec a (m + 1))| ≤
                    |ϕ (x + stepVec a (m + 1)) - ϕ x| + |ϕ x| := by
                  simpa only [sub_add_cancel] using
                    abs_add_le (ϕ (x + stepVec a (m + 1)) - ϕ x) (ϕ x)
                linarith
              calc
                ϕ (x + stepVec a (m + 1)) ^ 2 = |ϕ (x + stepVec a (m + 1))| ^ 2 := (sq_abs _).symm
                _ ≤ (3 * (l : ℝ) * lip) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
                _ = 9 * (l : ℝ) ^ 2 * lip ^ 2 := by ring
            have hwp_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..
            have hocc_y_nn := siteOccupation_nonneg (x + stepVec a (m + 1)) g
            have h1 : 2 * ϕ (x + stepVec a (m + 1)) ^ 2 * siteOccupation (x + stepVec a (m + 1)) g ≤
                18 * (l : ℝ) ^ 2 * lip ^ 2 * siteOccupation (x + stepVec a (m + 1)) g := by
              have := mul_le_mul_of_nonneg_right hphi_y hocc_y_nn
              linarith
            have h2 : 4 * ((m + 1 : ℕ) : ℝ) *
                (∑ k ∈ Finset.range (m + 1),
                  weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) ≤
                4 * (l : ℝ) *
                  (∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) :=
              mul_le_mul_of_nonneg_right (by linarith) hwp_nn
            have htr' : ϕ x ^ 2 * siteOccupation x g ≤
                18 * (l : ℝ) ^ 2 * lip ^ 2 * siteOccupation (x + stepVec a (m + 1)) g +
                  4 * (l : ℝ) *
                    (∑ k ∈ Finset.range (m + 1),
                      weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left htr' hw_nn
            linarith [show wallTouchWt l v a x *
                (18 * (l : ℝ) ^ 2 * lip ^ 2 * siteOccupation (x + stepVec a (m + 1)) g +
                  4 * (l : ℝ) *
                    ∑ k ∈ Finset.range (m + 1),
                      weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) =
              18 * (l : ℝ) ^ 2 * lip ^ 2 *
                (wallTouchWt l v a x * siteOccupation (x + stepVec a (m + 1)) g) +
              4 * (l : ℝ) *
                (wallTouchWt l v a x *
                  ∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) by ring]
          · rw [ite_eq_right hLx]
            have hocc_nn := siteOccupation_nonneg (x + stepVec a (m + 1)) g
            have hwp_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..
            have ha_nn : 0 ≤ (if x ∈ A then wallTouchWt l v a x else 0) := by
              by_cases hxA : x ∈ A <;> simp [hxA, hw_nn]
            positivity
        refine (Finset.sum_le_sum fun x _ => hpt_x x).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hshift_z :
            (∑ x : Sites .d3 L,
              (if x ∈ A then wallTouchWt l v a x else 0) *
                siteOccupation (x + stepVec a (m + 1)) g) ≤
            ∑ z : Sites .d3 L,
              (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                siteOccupation z g := by
          calc
            _ = ∑ z : Sites .d3 L,
                (if z - stepVec a (m + 1) ∈ A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                  siteOccupation z g := by
              refine (Equiv.sum_comp (Equiv.subRight (stepVec a (m + 1)))
                (fun x => (if x ∈ A then wallTouchWt l v a x else 0) *
                  siteOccupation (x + stepVec a (m + 1)) g)).symm.trans ?_
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Equiv.subRight_apply, sub_add_cancel]
            _ ≤ _ := by
              refine Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right ?_ (siteOccupation_nonneg z g)
              by_cases hxA : z - stepVec a (m + 1) ∈ A
              · have hz_th : z ∈ thicken .d3 r A := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, z - stepVec a (m + 1), hxA, ?_⟩
                  have hd := torusMaxDist_add_stepVec_le a (z - stepVec a (m + 1)) (m + 1)
                  rw [sub_add_cancel] at hd
                  have hd_r : (torusMaxDist z (z - stepVec a (m + 1)) : ℝ) ≤ (l : ℝ) := by
                    exact_mod_cast (hd.trans hml)
                  exact hd_r.trans hr_l
                rw [ite_eq_left hxA, ite_eq_left hz_th]
              · rw [ite_eq_right hxA]
                by_cases hz : z ∈ thicken .d3 r A <;> simp [hz, wallTouchWt_nonneg]
        have hw_kin := sum_wallTouch_step_weightedOrdCost_le hl1 h2l hL2 hR v a hml ϕ g
        have hm1 := mul_le_mul_of_nonneg_left hshift_z (show 0 ≤ 18 * (l : ℝ) ^ 2 * lip ^ 2 by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hw_kin (show 0 ≤ 4 * (l : ℝ) by positivity)
        linarith [show 4 * (l : ℝ) * ((2 / R ^ 2) * weightedKinetic .d3 R ϕ g) =
          (8 * (l : ℝ) / R ^ 2) * weightedKinetic .d3 R ϕ g by ring]
      -- Average `hLo_occ_m` over `m ∈ Finset.range l`
      have hLo_occ_avg :
          (l : ℝ) * (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
          (l : ℝ) * (36 * (l : ℝ) * E) := by
        have hsum_m := Finset.sum_le_sum hLo_occ_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        have hz_sum :
            (∑ z : Sites .d3 L, ∑ m ∈ Finset.range l,
              (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                siteOccupation z g) ≤
            2 * occupation .d3 (thicken .d3 r A) g := by
          have hpt_z : ∀ z : Sites .d3 L,
              (∑ m ∈ Finset.range l,
                (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                  siteOccupation z g) ≤
              2 * (if z ∈ thicken .d3 r A then siteOccupation z g else 0) := by
            intro z
            by_cases hz : z ∈ thicken .d3 r A
            · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (sum_wallTouchWt_succ_shifts_le hl1 h2l v z a) (siteOccupation_nonneg z g)
            · simp [hz]
          refine (Finset.sum_le_sum fun z _ => hpt_z z).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            sum_siteOccupation_eq (thicken .d3 r A) g]
        have hmul_z := mul_le_mul_of_nonneg_left hz_sum (show 0 ≤ 18 * (l : ℝ) ^ 2 * lip ^ 2 by positivity)
        have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ g
        have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
        have hdiff :
            (l : ℝ) * (36 * (l : ℝ) * E) -
              (18 * (l : ℝ) ^ 2 * lip ^ 2 * (2 * occupation .d3 (thicken .d3 r A) g) +
                (l : ℝ) * ((8 * (l : ℝ) / R ^ 2) * weightedKinetic .d3 R ϕ g)) =
            28 * (l : ℝ) ^ 2 * ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g) := by
          dsimp only [E]; ring
        have hrem : 0 ≤ 28 * (l : ℝ) ^ 2 * ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g) := by positivity
        linarith
      have hLo_occ :
          (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
          36 * (l : ℝ) * E :=
        le_of_mul_le_mul_left hLo_occ_avg hl_pos
      have hLo_nb :
          (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
          9 ^ 6 * (l : ℝ) ^ 6 *
            (∑ x : Sites .d3 L,
              if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hLx : Lo x
        · simp only [hLx, ↓reduceIte]
          have h1 := nearBallSinglets_le_siteOccupation hl1 x g
          have h2 := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (wallTouchWt_nonneg l v a x) (sq_nonneg (ϕ x)))
          linarith [show wallTouchWt l v a x * (ϕ x ^ 2 * (9 ^ 6 * (l : ℝ) ^ 6 * siteOccupation x g)) =
            9 ^ 6 * (l : ℝ) ^ 6 * (wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g)) by ring,
            show (wallTouchWt l v a x * ϕ x ^ 2) * nearBallSinglets l x g =
              wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) by ring,
            show (wallTouchWt l v a x * ϕ x ^ 2) * (9 ^ 6 * (l : ℝ) ^ 6 * siteOccupation x g) =
              9 ^ 6 * (l : ℝ) ^ 6 * (wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g)) by ring]
        · simp [hLx]
      calc
        _ ≤ 9 ^ 6 * (l : ℝ) ^ 6 * (36 * (l : ℝ) * E) :=
          hLo_nb.trans (mul_le_mul_of_nonneg_left hLo_occ (by positivity))
        _ = (9 ^ 6 * 36) * (l : ℝ) ^ 7 * E := by ring
    -- Part B: High-cutoff sites `Hi x`
    have hHi_bound :
        (∑ x : Sites .d3 L,
          if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
        (72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E := by
      have hHi_ratio : ∀ x : Sites .d3 L, Hi x → ∀ k ≤ l,
          ϕ x ^ 2 ≤ 4 * ϕ (x + stepVec a k) ^ 2 := by
        intro x hx k hkl
        have hkl_r : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
        have hstep := (lip_stepVec_le hL2 ϕ hlip0 hlip a k x).trans
          (mul_le_mul_of_nonneg_right hkl_r hlip0)
        have hdiff : |ϕ x| - |ϕ (x + stepVec a k)| ≤ (l : ℝ) * lip := by
          have h1 := abs_sub_abs_le_abs_sub (ϕ x) (ϕ (x + stepVec a k))
          rw [abs_sub_comm] at h1
          exact h1.trans hstep
        have hhalf : (1 / 2) * |ϕ x| < |ϕ (x + stepVec a k)| := by
          dsimp only [Hi] at hx; linarith
        have hle : |ϕ x| ≤ 2 * |ϕ (x + stepVec a k)| := by linarith
        calc
          ϕ x ^ 2 = |ϕ x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |ϕ (x + stepVec a k)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = 4 * |ϕ (x + stepVec a k)| ^ 2 := by ring
          _ = 4 * ϕ (x + stepVec a k) ^ 2 := by rw [sq_abs]
      have hHi_m : ∀ m ∈ Finset.range l,
          (∑ x : Sites .d3 L,
            if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
          12 * (∑ z : Sites .d3 L,
            wallTouchWt l v a (z - stepVec a (m + 1)) *
              (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g)) +
          (24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E := by
        intro m hm
        have hml : m + 1 ≤ l := by have := Finset.mem_range.mp hm; omega
        have hml_r : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
        have hpt_x : ∀ x : Sites .d3 L,
            (if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
              12 * (wallTouchWt l v a x *
                (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g)) +
              (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                ((8 * (wallTouchWt l v a x *
                    ∑ k ∈ Finset.range (m + 1),
                      weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g)) +
                 (4 * lip ^ 2 *
                    (if x ∈ A then wallTouchWt l v a x *
                      ∑ k ∈ Finset.range (m + 1), siteOccupation (x + stepVec a (k + 1)) g
                     else 0))) := by
          intro x
          have hw_nn := wallTouchWt_nonneg l v a x
          have hnb5_nn : 0 ≤ nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g :=
            Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Crude.singletIn_nonneg p q _ g
          by_cases hHx : Hi x
          · have hxA : x ∈ A := by
              apply hsupp; intro h0
              dsimp only [Hi] at hHx; rw [h0, abs_zero] at hHx
              have : 0 ≤ 2 * (l : ℝ) * lip := by positivity
              linarith
            rw [ite_eq_left hHx, ite_eq_left hxA]
            have hsh := nearBallSinglets_shift_lineWalk_le hl1 a x hml g
            rw [lineWalk_pathCost] at hsh
            have hpc_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => Plaquette.ordCost_nonneg ..
            have hsh_l : nearBallSinglets l x g ≤
                3 * nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g +
                  (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                    ∑ k ∈ Finset.range (m + 1),
                      ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g := by
              have hcoef : (3 * 9 ^ 6) * (l : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ≤
                  (3 * 9 ^ 6) * (l : ℝ) ^ 7 := by
                calc
                  (3 * 9 ^ 6) * (l : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ≤
                      (3 * 9 ^ 6) * (l : ℝ) ^ 6 * (l : ℝ) :=
                    mul_le_mul_of_nonneg_left hml_r (by positivity)
                  _ = (3 * 9 ^ 6) * (l : ℝ) ^ 7 := by ring
              have hm_pc := mul_le_mul_of_nonneg_right hcoef hpc_nn
              linarith
            have hphi_m1 := hHi_ratio x hHx (m + 1) hml
            have hterm1 : ϕ x ^ 2 * (3 * nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g) ≤
                12 * (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g) := by
              have := mul_le_mul_of_nonneg_right hphi_m1 hnb5_nn
              linarith
            have hterm2_sum :
                ϕ x ^ 2 * (∑ k ∈ Finset.range (m + 1),
                  ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g) ≤
                8 * (∑ k ∈ Finset.range (m + 1),
                  weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) +
                4 * lip ^ 2 * (∑ k ∈ Finset.range (m + 1),
                  siteOccupation (x + stepVec a (k + 1)) g) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun k hk => ?_
              have hkl : k ≤ l := by have := Finset.mem_range.mp hk; omega
              have hphi_k := hHi_ratio x hHx k hkl
              have hadj_k : (torusGraph Dim.d3.toNat L).Adj (x + stepVec a k) (x + stepVec a (k + 1)) := by
                rw [stepVec_succ, ← add_assoc]
                exact adj_add_single hL2 a (x + stepVec a k)
              have hadj_ord := phi_sq_ordCost_le_of_adj ϕ (hlip _ _ hadj_k) g
              have hmul4 := mul_le_mul_of_nonneg_right hphi_k
                (Plaquette.ordCost_nonneg (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g)
              linarith
            have hmul_phi := mul_le_mul_of_nonneg_left hsh_l (sq_nonneg (ϕ x))
            have hmul_39 := mul_le_mul_of_nonneg_left hterm2_sum
              (show 0 ≤ (3 * 9 ^ 6) * (l : ℝ) ^ 7 by positivity)
            have hcomb_x : ϕ x ^ 2 * nearBallSinglets l x g ≤
                12 * (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g) +
                (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                  (8 * (∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) +
                   4 * lip ^ 2 * (∑ k ∈ Finset.range (m + 1),
                    siteOccupation (x + stepVec a (k + 1)) g)) := by
              linarith [show ϕ x ^ 2 * ((3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                  ∑ k ∈ Finset.range (m + 1),
                    ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g) =
                (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                  (ϕ x ^ 2 * ∑ k ∈ Finset.range (m + 1),
                    ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g) by ring]
            have hmul_w := mul_le_mul_of_nonneg_left hcomb_x hw_nn
            exact hmul_w.trans (le_of_eq (by ring))
          · rw [ite_eq_right hHx]
            have hwp_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..
            have ho_ite_nn : 0 ≤ (if x ∈ A then wallTouchWt l v a x *
                ∑ k ∈ Finset.range (m + 1), siteOccupation (x + stepVec a (k + 1)) g else 0) := by
              split_ifs
              · exact mul_nonneg hw_nn (Finset.sum_nonneg fun _ _ => siteOccupation_nonneg _ g)
              · exact le_rfl
            positivity
        refine (Finset.sum_le_sum fun x _ => hpt_x x).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hshift_nb :
            (∑ x : Sites .d3 L,
              wallTouchWt l v a x *
                (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g)) =
            ∑ z : Sites .d3 L,
              wallTouchWt l v a (z - stepVec a (m + 1)) *
                (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g) := by
          refine (Equiv.sum_comp (Equiv.subRight (stepVec a (m + 1)))
            (fun x => wallTouchWt l v a x *
              (ϕ (x + stepVec a (m + 1)) ^ 2 *
                nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g))).symm.trans ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [Equiv.subRight_apply, sub_add_cancel]
        rw [hshift_nb]
        have hw_kin := sum_wallTouch_step_weightedOrdCost_le hl1 h2l hL2 hR v a hml ϕ g
        have hw_occ := sum_wallTouch_step_occ_le hl1 h2l A hr_l v a hml g
        have h8_kin := mul_le_mul_of_nonneg_left hw_kin (by norm_num : (0 : ℝ) ≤ 8)
        have h4_occ := mul_le_mul_of_nonneg_left hw_occ (show 0 ≤ 4 * lip ^ 2 by positivity)
        have hcomb_eo :
            8 * (∑ x : Sites .d3 L, wallTouchWt l v a x *
              ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) +
            4 * lip ^ 2 * (∑ x : Sites .d3 L,
              if x ∈ A then wallTouchWt l v a x *
                ∑ k ∈ Finset.range (m + 1), siteOccupation (x + stepVec a (k + 1)) g else 0) ≤
            16 * E := by
          have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
          have hdiff : 16 * E - (8 * ((2 / R ^ 2) * weightedKinetic .d3 R ϕ g) +
              4 * lip ^ 2 * (2 * occupation .d3 (thicken .d3 r A) g)) =
              8 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by
            dsimp only [E]; ring
          have hrem : 0 ≤ 8 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by positivity
          linarith
        have hmul_39 := mul_le_mul_of_nonneg_left hcomb_eo
          (show 0 ≤ (3 * 9 ^ 6) * (l : ℝ) ^ 7 by positivity)
        have h24 : (3 * 9 ^ 6) * (l : ℝ) ^ 7 * (16 * E) ≤ (24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E := by
          have : 0 ≤ (l : ℝ) ^ 7 * E := by positivity
          nlinarith
        linarith
      -- Average `hHi_m` over `m ∈ Finset.range l`
      have hHi_avg :
          (l : ℝ) * (∑ x : Sites .d3 L,
            if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
          (l : ℝ) * ((72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E) := by
        have hsum_m := Finset.sum_le_sum hHi_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        have hnb5_sum :
            (∑ z : Sites .d3 L, ∑ m ∈ Finset.range l,
              wallTouchWt l v a (z - stepVec a (m + 1)) *
                (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g)) ≤
            2 * (nearBallGenConst * ((5 * l : ℕ) : ℝ) ^ 8 * E) := by
          have hpt_z : ∀ z : Sites .d3 L,
              (∑ m ∈ Finset.range l,
                wallTouchWt l v a (z - stepVec a (m + 1)) *
                  (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g)) ≤
              2 * (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g) := by
            intro z
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right
              (sum_wallTouchWt_succ_shifts_le hl1 h2l v z a) ?_
            exact mul_nonneg (sq_nonneg (ϕ z))
              (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Crude.singletIn_nonneg p q _ g)
          refine (Finset.sum_le_sum fun z _ => hpt_z z).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_phi_sq_nearBallSingletsGen_le (b := 5 * l) (by omega) (by omega)
              A hr hR hlip0 ϕ hsupp hlip g)
            (by norm_num)
        have h12 := mul_le_mul_of_nonneg_left hnb5_sum (by norm_num : (0 : ℝ) ≤ 12)
        have h24_72 :
            12 * (2 * (nearBallGenConst * ((5 * l : ℕ) : ℝ) ^ 8 * E)) ≤
              (l : ℝ) * ((72 * 5 ^ 8 * nearBallGenConst) * (l : ℝ) ^ 7 * E) := by
          push_cast
          have hdiff : (l : ℝ) * ((72 * 5 ^ 8 * nearBallGenConst) * (l : ℝ) ^ 7 * E) -
              12 * (2 * (nearBallGenConst * (5 * (l : ℝ)) ^ 8 * E)) =
              48 * 5 ^ 8 * nearBallGenConst * (l : ℝ) ^ 8 * E := by ring
          have := nearBallGenConst_pos
          have hrem : 0 ≤ 48 * 5 ^ 8 * nearBallGenConst * (l : ℝ) ^ 8 * E := by positivity
          linarith
        linarith
      exact le_of_mul_le_mul_left hHi_avg hl_pos
    linarith
  have hsum3 :
      (∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
        wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g)) ≤
      3 * ((9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
        (l : ℝ) ^ 7 * E) := by
    refine (Finset.sum_le_sum fun a _ => hdir a).trans (le_of_eq ?_)
    have hc3 : Fintype.card (Fin Dim.d3.toNat) = 3 := rfl
    simp only [Finset.sum_const, Finset.card_univ, hc3, nsmul_eq_mul]
    norm_num
  calc
    (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
        ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
          wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) ≤
      (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
        (3 * ((9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
          (l : ℝ) ^ 7 * E)) :=
      mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ ≤ (wallTailConst / κ ^ 2) * (l : ℝ) ^ 2 * E := by
      unfold wallTailConst
      have := nearBallGenConst_pos
      have hl5 : (l : ℝ) ^ 5 ≠ 0 := (pow_pos hl_pos 5).ne'
      have hκ2 : κ ^ 2 ≠ 0 := (pow_pos hκ 2).ne'
      have heq :
          (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
            (3 * ((9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
              (l : ℝ) ^ 7 * E)) =
          (24 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) / κ ^ 2) *
            (l : ℝ) ^ 2 * E := by
        field_simp [hl5, hκ2]
        ring
      rw [heq]
      have hcoef :
          24 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) ≤
            24 * (8 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16)) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (by positivity))
          (sq_nonneg _)) hE

end WallTailEstimate

end WeakExchange.Flex.Marks
