-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from FixedMarksPointwise for rectangular meshes with one uniform constant.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexCells
public import WeakExchange.FlexDefs
public import WeakExchange.FlexSums
public import WeakExchange.FlexMarksSite
public import WeakExchange.FlexMarksWall
import all WeakExchange.FlexBonds
import all HubbardDoping.Body.Bonds
import all WeakExchange.FixedMarksPointwise
import Mathlib

/-! # Pointwise decomposition and hole-sector sums on a rectangular mesh

The single-cell measurement inequality works for arbitrary cell maps. The
hole-sector identities use the original family and involve no mesh.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex.Marks

open WeakExchange.FixedMarks
open WeakExchange.FixedShift (family family_valid)
open WeakExchange.Outside WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open HubbardTexture (T3 ee)
open MeasureTheory Classical
open scoped BigOperators

section Pointwise

variable [Mesh]

private lemma drop_split {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L)
    (h : DropB κ l v Y ω a x) :
    droppedBond l v κ ω Y a x ∨
      (weakBond l v κ ω Y a x ∧
        (κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v x)).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v (x + Pi.single a 1))).2.card : ℝ))) := by
  by_cases hw : weakBond l v κ ω Y a x
  · right
    refine ⟨hw, ?_⟩
    by_cases hx : κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v x)).2.card : ℝ)
    · exact Or.inl hx
    · right
      by_contra hy
      apply h.2
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, le_of_not_gt hx, le_of_not_gt hy,
        hw.2.2.2.2.2.2⟩
  · exact Or.inl ⟨h.1, hw⟩

private lemma marked_split {L : ℕ} [NeZero L]
    (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (x : T3 L)
    (h : Marked b κ l v Y ω x) :
    (∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1)) ∨
    ∃ a,
      (weakBond l v κ ω Y a x ∧
        (κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v x)).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v (x + Pi.single a 1))).2.card : ℝ))) ∨
      (weakBond l v κ ω Y a (x - Pi.single a 1) ∧
        (κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v (x - Pi.single a 1))).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v x)).2.card : ℝ))) := by
  rcases h.2 with ⟨a, ha | ha⟩
  · rcases drop_split κ l v Y ω a x ha.1 with hd | hw
    · exact Or.inl ⟨a, Or.inl hd⟩
    · exact Or.inr ⟨a, Or.inl hw⟩
  · rcases drop_split κ l v Y ω a (x - Pi.single a 1) ha.1 with hd | hw
    · exact Or.inl ⟨a, Or.inr hd⟩
    · refine Or.inr ⟨a, Or.inr ?_⟩
      simpa only [sub_add_cancel] using hw

private lemma near_neighbor_cell {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v : T3 L)
    (a : Fin 3) (x y q : T3 L)
    (hy : y = x ∨ y = x + Pi.single a 1 ∨ y = x - Pi.single a 1)
    (hq : cellIdx l v q = cellIdx l v y) :
    Body.Near (4 * l) x q := by
  have hn := near_of_same_cell l hl hL v y q hq.symm
  rcases hy with rfl | hstep
  · exact near_mono (by omega) hn
  · exact near_mono (by omega) (near_step a hstep hn)

private lemma cell_card_half {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 5 ≤ l) (hL : l ≤ L)
    (v : T3 L) (Y : Finset (T3 L)) (x y : T3 L)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v y) :
    l ^ 3 ≤ 2 * (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card := by
  have hsize := cell_card_bounds l (by omega) hL v y x (insert x Y) (by
    intro z hz hzy
    rcases Finset.mem_insert.mp hz with h | h
    · exact h
    · exact absurd hzy (hY z h))
  exact (scale_nat 3 l (by decide) hl).2.2.trans (Nat.mul_le_mul_left 2 hsize.2.2.1)

private lemma oldweak_cell_tail {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x y : T3 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ)
    (hg : IsHoleFamily Y g)
    (hx : x = z ∨ x = z + Pi.single a 1)
    (hy : y = z ∨ y = z + Pi.single a 1)
    (hw : ∃ η : T3 L → Label (T3 L), weakBond l v κ η Y a z) :
    (∫ ω : T3 L → Label (T3 L),
      (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v y)).2.card : ℝ) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
      4 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x) := by
  obtain ⟨η, hη⟩ := hw
  have hY : ∀ w ∈ Y, cellIdx l v w ≠ cellIdx l v y := by
    intro w hw'
    rcases hy with rfl | rfl
    · exact (hη.2.2.2.1 w hw').1
    · exact (hη.2.2.2.1 w hw').2
  have hxy : y = x ∨ y = x + Pi.single a 1 ∨ y = x - Pi.single a 1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl rfl
  let S := cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)
  have hsize : l ^ 3 ≤ 2 * S.card := cell_card_half l hl hL v Y x y hY
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hsizeR : (l : ℝ) ^ 3 ≤ 2 * (S.card : ℝ) := by exact_mod_cast hsize
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have hp := pow_pos hlpos 3
    linarith
  have hcoef : 2 / (S.card : ℝ) ≤ 4 / (l : ℝ) ^ 3 :=
    (div_le_div_iff₀ hSpos (pow_pos hlpos 3)).mpr (by nlinarith)
  have hpairs : (∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q (g x)) ≤
      nearPairs l Y x (g x) :=
    sum_le_nearPairs' l Y S x (g x) fun q hq =>
      ⟨(Finset.mem_filter.mp hq).2.2,
        near_neighbor_cell l (by omega) hL v a x y q hxy (Finset.mem_filter.mp hq).2.1⟩
  have hpairs0 : 0 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q (g x) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => pairE_nonneg' p q (g x)
  calc
    _ ≤ (1 / (κ ^ 2 * (l : ℝ) ^ 2)) *
        (2 / (S.card : ℝ) *
          ∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q (g x)) :=
      one_cell_tail (cellIdx l v) (insert x Y) (g x) (hg.2 x) (cellIdx l v y)
        (κ ^ 2 * (l : ℝ) ^ 2) (by positivity)
    _ ≤ (1 / (κ ^ 2 * (l : ℝ) ^ 2)) * (4 / (l : ℝ) ^ 3 * nearPairs l Y x (g x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcoef hpairs hpairs0 (by positivity)) (by positivity)
    _ = _ := by
      field_simp [ne_of_gt hκ, ne_of_gt hlpos]

private lemma tail_integrable {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (x i : T3 L) (t : ℝ) :
    Integrable (fun ω : T3 L → Label (T3 L) =>
      if t < ((ω i).2.card : ℝ) then ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) := by
  have h := (integral_ampl (cellIdx l v) (insert x Y) (g x) (hg.2 x)).1
  have hc : Measurable (fun B : Finset (T3 L) => (B.card : ℝ)) := fun _ _ => trivial
  have hm : Measurable (fun ω : T3 L → Label (T3 L) => ((ω i).2.card : ℝ)) :=
    hc.comp (measurable_snd.comp (measurable_pi_apply i))
  have hs : MeasurableSet {ω : T3 L → Label (T3 L) | t < ((ω i).2.card : ℝ)} :=
    measurableSet_lt measurable_const hm
  refine (h.indicator hs).congr (ae_of_all _ fun ω => ?_)
  by_cases hω : t < ((ω i).2.card : ℝ)
  · rw [Set.indicator_of_mem (show ω ∈ {ω : T3 L → Label (T3 L) | t < ((ω i).2.card : ℝ)} from hω)]
    exact (ite_eq_left hω).symm
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : T3 L → Label (T3 L) | t < ((ω i).2.card : ℝ)} from hω)]
    exact (ite_eq_right hω).symm

private def wallTail {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x : T3 L) (ω : T3 L → Label (T3 L)) : ℝ :=
  if ∃ η : T3 L → Label (T3 L), weakBond l v κ η Y a z then
    (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v z)).2.card : ℝ) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
    (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v (z + Pi.single a 1))).2.card : ℝ) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0)
  else 0

private lemma wallTail_nonneg {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x : T3 L) (ω : T3 L → Label (T3 L)) :
    0 ≤ wallTail l κ v Y g a z x ω := by
  unfold wallTail
  split_ifs <;> positivity

private lemma wallTail_bound {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x : T3 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hg : IsHoleFamily Y g)
    (hx : x = z ∨ x = z + Pi.single a 1) :
    Integrable (wallTail l κ v Y g a z x) (allMeasure _ _) ∧
    (∫ ω, wallTail l κ v Y g a z x ω ∂allMeasure _ _) ≤
      if cellIdx l v z = cellIdx l v (z + Pi.single a 1) then 0 else
        8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x) := by
  have hn := nearPairs_nonneg' l Y x (g x)
  have hpos : 0 ≤ 8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x) := by positivity
  by_cases hw : ∃ η : T3 L → Label (T3 L), weakBond l v κ η Y a z
  · have e : wallTail l κ v Y g a z x = fun ω =>
        (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v z)).2.card : ℝ) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
        (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (cellIdx l v (z + Pi.single a 1))).2.card : ℝ) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) := by
      funext ω; unfold wallTail; exact ite_eq_left hw
    have i1 := tail_integrable l v Y g hg x (cellIdx l v z) (κ ^ 2 * (l : ℝ) ^ 2)
    have i2 := tail_integrable l v Y g hg x (cellIdx l v (z + Pi.single a 1)) (κ ^ 2 * (l : ℝ) ^ 2)
    have b1 := oldweak_cell_tail l κ v Y g a z x z hl hL hκ hg hx (Or.inl rfl) hw
    have b2 := oldweak_cell_tail l κ v Y g a z x (z + Pi.single a 1) hl hL hκ hg hx (Or.inr rfl) hw
    obtain ⟨η, hη⟩ := hw
    rw [e, ite_eq_right hη.1]
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2]
    exact (add_le_add b1 b2).trans (le_of_eq (by ring))
  · have e : wallTail l κ v Y g a z x = fun _ => 0 := by
      funext ω; unfold wallTail; exact ite_eq_right hw
    rw [e]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    split_ifs
    · exact le_rfl
    · exact hpos

/-- Pointwise bound on the marked-site integral for a single `(Y, x)` at any fixed shift `v`. -/
theorem marked_point_le {L : ℕ} [NeZero L] (b l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (x : T3 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hg : IsHoleFamily Y g)
    (hi : Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _)) :
    (∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
      (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) +
      ∑ a : Fin 3,
        ((if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 0 else
            8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x)) +
         (if cellIdx l v (x - Pi.single a 1) = cellIdx l v (x - Pi.single a 1 + Pi.single a 1) then 0 else
            8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x))) := by
  have t1 := fun a => wallTail_bound l κ v Y g a x x hl hL hκ hg (Or.inl rfl)
  have t2 := fun a => wallTail_bound l κ v Y g a (x - Pi.single a 1) x hl hL hκ hg
    (Or.inr (sub_add_cancel x (Pi.single a 1)).symm)
  have hs : ∀ a, Integrable (fun ω => wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω)
      (allMeasure _ _) := fun a => (t1 a).1.add (t2 a).1
  have hS : Integrable (fun ω => ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω))
      (allMeasure _ _) := integrable_finsetSum _ fun a _ => hs a
  have hn : ∀ ω a, 0 ≤ wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω :=
    fun ω a => add_nonneg (wallTail_nonneg ..) (wallTail_nonneg ..)
  have hn' : ∀ ω, 0 ≤ ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω) :=
    fun ω => Finset.sum_nonneg fun a _ => hn ω a
  have hadd_int : Integrable (fun ω =>
      (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω))
      (allMeasure _ _) := hi.add hS
  calc
    _ ≤ ∫ ω, ((if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
        ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω)) ∂allMeasure _ _ := by
      apply integral_le_of_nonneg_le _ _ _ (fun ω => by split_ifs <;> positivity) hadd_int
      intro ω
      have hD : 0 ≤ (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) := by split_ifs <;> positivity
      by_cases hm : Marked b κ l v Y ω x
      · rw [ite_eq_left hm]
        rcases marked_split b κ l v Y ω x hm with hd | ⟨a, ha⟩
        · rw [ite_eq_left hd]
          exact le_add_of_nonneg_right (hn' ω)
        · have hle : ‖amplAt l v Y g ω x‖ ^ 2 ≤
              wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω := by
            rcases ha with ⟨hw, hc⟩ | ⟨hw, hc⟩
            · have h1 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ wallTail l κ v Y g a x x ω := by
                unfold wallTail
                rw [ite_eq_left ⟨ω, hw⟩]
                rcases hc with hc | hc
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
              exact h1.trans (le_add_of_nonneg_right (wallTail_nonneg ..))
            · have h1 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ wallTail l κ v Y g a (x - Pi.single a 1) x ω := by
                unfold wallTail
                rw [ite_eq_left ⟨ω, hw⟩, sub_add_cancel]
                rcases hc with hc | hc
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
              exact h1.trans (le_add_of_nonneg_left (wallTail_nonneg ..))
          exact (hle.trans (Finset.single_le_sum (fun a _ => hn ω a) (Finset.mem_univ a))).trans
            (le_add_of_nonneg_left hD)
      · rw [ite_eq_right hm]
        exact add_nonneg hD (hn' ω)
    _ = (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) +
        ∑ a, ((∫ ω, wallTail l κ v Y g a x x ω ∂allMeasure _ _) +
          ∫ ω, wallTail l κ v Y g a (x - Pi.single a 1) x ω ∂allMeasure _ _) := by
      rw [integral_add hi hS, integral_finsetSum _ fun a _ => hs a]
      congr 1
      exact Finset.sum_congr rfl fun a _ => integral_add (t1 a).1 (t2 a).1
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun a _ => add_le_add (t1 a).2 (t2 a).2)

end Pointwise

section HoleSectorSum

/-- **Fixed-shift hole-sector decomposition of `sumM`:**
At every cell shift `v`, `sumM b κ l v (family g ϕ)` is bounded by the `ϕ²`-weighted close-hole
sum plus `O(κ⁻⁴)` global singlet/occupation remainders plus `O(κ⁻² l⁻⁵)` wall-touching
ball-singlet sums. -/
theorem sumM_family_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ [Mesh] {L : ℕ} [NeZero L] (b l : ℕ) (κ : ℝ) (v : Sites .d3 L)
        (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 →
        sumM b κ l v (family g ϕ) ≤
          (∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g) +
          (C₀ / κ ^ 4) *
            ((∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 +
             (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 +
             weightedOccupation ϕ g / (l : ℝ) ^ 6) +
          (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
            ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
              wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) := by
  obtain ⟨Cm, hCm, hmark⟩ := marked_site 3 (by norm_num)
  refine ⟨Cm, hCm, ?_⟩
  intro _ L _ b l κ v ϕ g hl h16 hκ hκ1
  let G := family g ϕ
  have hlL : l ≤ L := by omega
  have hg (Y : Region .d3 L) : IsHoleFamily Y (G Y) := family_valid g ϕ Y
  let e3 : Fin 3 ≃ Fin Dim.d3.toNat := finCongr rfl
  have he3_single (a : Fin 3) :
      (Pi.single (e3 a) 1 : Sites .d3 L) = (Pi.single a 1 : T3 L) := by
    funext j; rfl
  have hpoint (Y : Region .d3 L) (x : Sites .d3 L) :
      (∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
        ∂allMeasure _ _) ≤
      ((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
        (Cm / κ ^ 4) *
          ((∑ a : Fin Dim.d3.toNat,
              (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
               sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
            nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
            sqn (G Y x) / (l : ℝ) ^ 6)) +
      ∑ a : Fin Dim.d3.toNat,
        wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) := by
    let x3 : T3 L := x
    let v3 : T3 L := v
    let Y3 : Finset (T3 L) := Y
    let g3 : T3 L → Cfg (T3 L) → ℂ := G Y
    obtain ⟨hmi, hmb⟩ := hmark L l v3 κ Y3 g3 x3 hl h16 hκ hκ1 (hg Y)
    have hmp := marked_point_le b l κ v3 Y3 g3 x3 hl hlL hκ (hg Y) hmi
    have hsite_sum :
        (∑ a : Fin 3,
          (sitePairs l Y3 x3 (x3 + (Pi.single a 1 : T3 L)) (g3 x3) +
           sitePairs l Y3 x3 (x3 - (Pi.single a 1 : T3 L)) (g3 x3))) =
        ∑ a : Fin Dim.d3.toNat,
          (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
           sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x)) := by
      rw [← e3.sum_comp]
      exact Finset.sum_congr rfl fun a _ => rfl
    have hmb_rhs :
        (if ∃ z ∈ Y3, Body.Near (4 * l) x3 z then sqn (g3 x3) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin 3,
                (sitePairs l Y3 x3 (x3 + (Pi.single a 1 : T3 L)) (g3 x3) +
                 sitePairs l Y3 x3 (x3 - (Pi.single a 1 : T3 L)) (g3 x3))) / (l : ℝ) ^ 3 +
              nearPairs l Y3 x3 (g3 x3) / (l : ℝ) ^ (2 * 3) +
              sqn (g3 x3) / (l : ℝ) ^ (2 * 3)) =
        (if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6) := by
      rw [hsite_sum]
      have hpow : (l : ℝ) ^ (2 * 3) = (l : ℝ) ^ 6 := by norm_num
      rw [hpow]
      rfl
    have hwall_eq :
        (∑ a : Fin 3,
          ((if cellIdx l v3 x3 =
              cellIdx l v3 (x3 + (Pi.single a 1 : T3 L)) then 0 else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y3 x3 (g3 x3)) +
           (if cellIdx l v3 (x3 - (Pi.single a 1 : T3 L)) =
              cellIdx l v3
                (x3 - (Pi.single a 1 : T3 L) + (Pi.single a 1 : T3 L)) then 0 else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y3 x3 (g3 x3)))) =
        ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) := by
      rw [← e3.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hbody :
          ((if cellIdx l v x =
              cellIdx l v (x + (Pi.single (e3 a) 1 : Sites .d3 L)) then (0 : ℝ) else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) +
           (if cellIdx l v (x - (Pi.single (e3 a) 1 : Sites .d3 L)) =
              cellIdx l v
                (x - (Pi.single (e3 a) 1 : Sites .d3 L) + (Pi.single (e3 a) 1 : Sites .d3 L))
            then (0 : ℝ) else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) =
          wallTouchWt l v (e3 a) x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) := by
        unfold wallTouchWt
        split_ifs <;> ring
      exact hbody
    exact hmp.trans (add_le_add (hmb.trans (le_of_eq hmb_rhs)) (le_of_eq hwall_eq))
  have hsumM : sumM b κ l v G ≤
      ∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        (((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6)) +
        ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) :=
    Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => hpoint Y x
  refine hsumM.trans (le_of_eq ?_)
  have h1 : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
      if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) =
      ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_close_family l g ϕ x
  have ha : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
      (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
       sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) =
      ∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_sitePairs_neighbors_family l g ϕ x
  have hb : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, nearPairs l Y x (G Y x)) =
      ∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_nearPairs_family l g ϕ x
  have hc : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, sqn (G Y x)) =
      weightedOccupation ϕ g := sum_sqn_family g ϕ
  have h2 : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
      (Cm / κ ^ 4) *
        ((∑ a : Fin Dim.d3.toNat,
            (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
             sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
          nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
          sqn (G Y x) / (l : ℝ) ^ 6)) =
      (Cm / κ ^ 4) *
        ((∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 +
         (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 +
         weightedOccupation ϕ g / (l : ℝ) ^ 6) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
          ((∑ a : Fin Dim.d3.toNat,
              (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
               sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
            nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
            sqn (G Y x) / (l : ℝ) ^ 6)) =
        (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
            (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
             sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
        (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6 +
        (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, sqn (G Y x)) / (l : ℝ) ^ 6 := by
          have hinner (Y : Region .d3 L) :
              (∑ x : Sites .d3 L,
                ((∑ a : Fin Dim.d3.toNat,
                    (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                     sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
                  nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
                  sqn (G Y x) / (l : ℝ) ^ 6)) =
              (∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
                  (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                   sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              (∑ x : Sites .d3 L, nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6 +
              (∑ x : Sites .d3 L, sqn (G Y x)) / (l : ℝ) ^ 6 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
      _ = _ := by rw [ha, hb, hc]
  have h3 : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
      wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) =
      (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
        ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
          wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) := by
    calc
      _ = ∑ x : Sites .d3 L, ∑ Y : Region .d3 L, ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) :=
        Finset.sum_comm
      _ = ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat, ∑ Y : Region .d3 L,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L, ∑ Y : Region .d3 L,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) :=
        Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_nearPairs_family l g ϕ x]
        ring
  calc
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        (((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6)) +
        ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)))) =
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
          if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6)) +
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun Y _ => by rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = _ := by rw [h1, h2, h3]

end HoleSectorSum

end WeakExchange.Flex.Marks
