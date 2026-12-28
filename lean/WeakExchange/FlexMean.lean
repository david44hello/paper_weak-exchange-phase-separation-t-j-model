-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexErrors
public import WeakExchange.FlexSize
public import HubbardTexture.Angle.Mean
import all HubbardTexture.Angle.Mean
import Mathlib

/-! # Mean estimates inside a rectangular cell -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Classical

variable [Mesh]

private lemma mean_errPair_nonneg {L : ℕ} [NeZero L]
    (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) :
    0 ≤ errPair ρ l v Y g ω := by
  classical
  unfold errPair
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => by
      split_ifs <;> positivity

private def mean_phi {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (s : T3 L) (ω : T3 L → Label (T3 L)) : ℝ :=
  if (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧
      cellIdx l v (s - ee a) = cellIdx l v s then
    ∑ y, if cellIdx l v y = cellIdx l v s ∧
        ¬Flipped l v ω y ∧ y ≠ s then
      ‖amplAt l v Y g ω (s - ee a) - amplAt l v Y g ω y‖ ^ 2
    else 0
  else 0

private lemma mean_phi_nonneg {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (s : T3 L) (ω : T3 L → Label (T3 L)) :
    0 ≤ mean_phi κ l v Y g a s ω := by
  classical
  unfold mean_phi
  split_ifs
  · exact Finset.sum_nonneg fun y _ => by
      split_ifs <;> positivity
  · exact le_rfl

private lemma mean_measurable_phi {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (s : T3 L) :
    Measurable (mean_phi κ l v Y g a s) := by
  classical
  have hc : MeasurableSet
      {ω : T3 L → Label (T3 L) |
        (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
        ¬Flipped l v ω (s - ee a) ∧
        cellIdx l v (s - ee a) = cellIdx l v s} := by
    exact measurable_flips
      (fun B : T3 L → Finset (T3 L) =>
        (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((B (cellIdx l v s)).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
        (s - ee a) ∉ B (cellIdx l v (s - ee a)) ∧
        cellIdx l v (s - ee a) = cellIdx l v s)
  have hsum : Measurable
      (fun ω : T3 L → Label (T3 L) =>
        ∑ y, if cellIdx l v y = cellIdx l v s ∧
            ¬Flipped l v ω y ∧ y ≠ s then
          ‖amplAt l v Y g ω (s - ee a) - amplAt l v Y g ω y‖ ^ 2
        else 0) := by
    apply Finset.measurable_sum
    intro y hy
    have hcy : MeasurableSet
        {ω : T3 L → Label (T3 L) |
          cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s} := by
      exact measurable_flips
        (fun B : T3 L → Finset (T3 L) =>
          cellIdx l v y = cellIdx l v s ∧
          y ∉ B (cellIdx l v y) ∧ y ≠ s)
    exact Measurable.ite hcy
      (((measurable_amplAt l v Y g (s - ee a)).sub
        (measurable_amplAt l v Y g y)).norm.pow_const 2)
      measurable_const
  unfold mean_phi
  exact Measurable.ite hc hsum measurable_const

private lemma mean_addFlip_flipped {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L))
    (s x : T3 L) (hxs : x ≠ s) :
    Flipped l v (addFlip l v ω s) x ↔ Flipped l v ω x := by
  classical
  by_cases hc : cellIdx l v x = cellIdx l v s
  · simp [Flipped, addFlip, hc, hxs]
  · simp [Flipped, addFlip, hc]

private lemma mean_errMean_eq {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hL : 2 ≤ L) (ω : T3 L → Label (T3 L)) :
    errMean κ l v Y g a ω =
      ∑ s, if ¬Flipped l v ω s then
        mean_phi κ l v Y g a s (addFlip l v ω s)
      else 0 := by
  classical
  unfold errMean
  apply Finset.sum_congr rfl
  intro s hs_univ
  by_cases hs : Flipped l v ω s
  · simp [hs]
  · have hsB : s ∉ (ω (cellIdx l v s)).2 := hs
    have hzs : s - ee a ≠ s := mean_predecessor_ne hL a s
    have hcard :
        (((addFlip l v ω s) (cellIdx l v s)).2.card : ℝ) =
          ((ω (cellIdx l v s)).2.card : ℝ) + 1 := by
      simp [addFlip, Finset.card_insert_of_notMem hsB]
    have hcond :
        ((∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
          (((addFlip l v ω s) (cellIdx l v s)).2.card : ℝ) ≤
            κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
          ¬Flipped l v (addFlip l v ω s) (s - ee a) ∧
          cellIdx l v (s - ee a) = cellIdx l v s) ↔
        (Quiet κ l v Y ω (cellIdx l v s) ∧
          ¬Flipped l v ω (s - ee a) ∧
          cellIdx l v (s - ee a) = cellIdx l v s) := by
      rw [hcard, mean_addFlip_flipped l v ω s (s - ee a) hzs]
      unfold Quiet
      constructor
      · rintro ⟨hY, hB, hz, hc⟩
        exact ⟨⟨hY, by linarith⟩, hz, hc⟩
      · rintro ⟨⟨hY, hB⟩, hz, hc⟩
        exact ⟨hY, add_le_add hB le_rfl, hz, hc⟩
    have hinner :
        (∑ y : T3 L, if cellIdx l v y = cellIdx l v s ∧
            ¬Flipped l v ω y ∧ y ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) -
            amplAt l v Y g (addFlip l v ω s) y‖ ^ 2
        else 0) =
        ∑ y : T3 L, if cellIdx l v y = cellIdx l v s ∧
            ¬Flipped l v (addFlip l v ω s) y ∧ y ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) -
            amplAt l v Y g (addFlip l v ω s) y‖ ^ 2
        else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hys : y = s
      · subst y
        simp
      · simp only [mean_addFlip_flipped l v ω s y hys]
    simp only [hs, not_false_eq_true, true_and, ite_true]
    unfold mean_phi
    rw [hinner]
    exact if_congr hcond.symm rfl rfl

/-! ### Counting sites near a given site of a cell -/

open Classical in
/-- One coordinate: at least `ρ` points of an interval of the division lie within distance `ρ` of a given point of it. -/
private lemma mean_near_coordinate {L : ℕ} [NeZero L] (l ρ : ℕ) (hL : l ≤ L) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (a : ℕ) (v x : ZMod L) :
    ρ ≤ (Finset.univ.filter fun y : ZMod L =>

      (locate l L a (x - v).val : ZMod L) = (locate l L a (y - v).val : ZMod L) ∧
        ∃ u : ℤ, |u| ≤ ρ ∧ y = x + (u : ZMod L)).card := by
  obtain ⟨p, hp⟩ : ∃ p, p = (x - v).val := ⟨_, rfl⟩
  have hpL : p < L := hp ▸ ZMod.val_lt _
  have hl : 1 ≤ l := by omega
  let q := locate l L a p
  have hi : q < num l L := Mesh.idx_lt l L a p hl hL hpL
  have hx := (Mesh.idx_iff l L a q p hl hL hi hpL).mp rfl
  have hb := Mesh.bound l L a q hl hL
  have he := Mesh.end_le l L a q hi
  let t := max (leftEnd l L a q) (p+1-ρ)
  have ht : leftEnd l L a q ≤ t ∧ t ≤ p ∧ p < t+ρ ∧
      t+ρ ≤ leftEnd l L a q + lenCell l L a q := by unfold t; omega
  rw [← hp]
  have hidx (i) (hi' : i < ρ) : locate l L a (t+i) = locate l L a p :=
    (Mesh.idx_iff l L a q (t+i) hl hL hi (by omega)).mpr (by omega)
  let f : ℕ → ZMod L := fun i => ((t + i : ℕ) : ZMod L) + v
  have hval : ∀ i < ρ, (f i - v).val = t + i := by
    intro i hi
    have : t + i < L := by omega
    simp only [f, add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt this]
  calc ρ = ((Finset.range ρ).image f).card := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        have h2 : (f i - v).val = (f j - v).val := by rw [h]
        rw [hval i (Finset.mem_range.mp hi), hval j (Finset.mem_range.mp hj)] at h2
        omega
    _ ≤ _ := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        have hi' := Finset.mem_range.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ((t + i : ℕ) : ℤ) - p, ?_, ?_⟩
        · rw [hval i hi', hidx i hi']
        · rw [abs_le]
          constructor <;> omega
        · have h1 : (p : ZMod L) = x - v := by rw [hp, ZMod.natCast_zmod_val]
          simp only [f, Int.cast_sub, Int.cast_natCast, h1]
          ring

/-- At least `ρ³` sites of a cell lie within distance `ρ` of a given site of it. -/
private lemma mean_near_cell {L : ℕ} [NeZero L] (l ρ : ℕ) (hL : l ≤ L) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l) (v z : T3 L) :
    ∃ N : Finset (T3 L), ρ ^ 3 ≤ N.card ∧ ∀ w ∈ N, cellIdx l v z = cellIdx l v w ∧ Near ρ z w := by
  classical
  let s : Fin 3 → Finset (ZMod L) := fun j => Finset.univ.filter fun y : ZMod L =>

    (locate l L j.val (z j - v j).val : ZMod L) = (locate l L j.val (y - v j).val : ZMod L) ∧
      ∃ u : ℤ, |u| ≤ ρ ∧ y = z j + (u : ZMod L)
  refine ⟨Fintype.piFinset s, ?_, fun w hw => ?_⟩
  · rw [Fintype.card_piFinset]
    calc ρ ^ 3 = ∏ _j : Fin 3, ρ := by simp
      _ ≤ _ := Finset.prod_le_prod fun j _ => mean_near_coordinate l ρ hL hρ hρl j.val (v j) (z j)
  · have h : ∀ j, _ := fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw j)).2
    choose h1 u h2 h3 using h
    exact ⟨funext h1, u, h2, funext h3⟩

private def mean_row {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) (x : T3 L) : ℝ :=
  ∑ x', if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
    ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0

private lemma mean_row_nonneg {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) (x : T3 L) : 0 ≤ mean_row ρ l v Y g ω x := by
  unfold mean_row
  exact Finset.sum_nonneg fun x' _ => by split_ifs <;> positivity

/-- The conditions on the flipped site `s` in the sum. -/
private def mean_good {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (s : T3 L) : Prop :=
  Flipped l v ω s ∧ ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1

open Classical in
/-- The estimate for one flipped site `s`: the hole at `s - e_a` is compared with the holes near it, and these with the holes
anywhere in the cell. -/
private lemma mean_one_site {L : ℕ} [NeZero L] (κ : ℝ) (l ρ : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (hL : 2 * l ≤ L) (hκl : 1 ≤ κ * l) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3) (ω : T3 L → Label (T3 L)) (s : T3 L) :
    (if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) ≤
      32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 3 * ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := by
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  have hrhs : 0 ≤ 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 3 * ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := by
    have h1 := mean_row_nonneg ρ l v Y g ω (s - ee a)
    have h2 : 0 ≤ ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact mean_row_nonneg _ _ _ _ _ _ _
      · exact le_rfl
    positivity
  by_cases hs : Flipped l v ω s
  swap
  · rw [ite_eq_right hs]; exact hrhs
  rw [ite_eq_left hs]
  unfold mean_phi
  by_cases hc : (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s
  swap
  · rw [ite_eq_right hc]; exact hrhs
  rw [ite_eq_left hc]
  obtain ⟨-, hB, hz, hcell⟩ := hc
  have hgood : mean_good κ l v ω s := ⟨hs, hB⟩
  obtain ⟨N, hN, hN'⟩ := mean_near_cell l ρ (by omega) hρ hρl v (s - ee a)
  let Q : Finset (T3 L) := N \ (ω (cellIdx l v s)).2
  let S : Finset (T3 L) := Finset.univ.filter fun y => cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s
  have hQ : ∀ w ∈ Q, cellIdx l v (s - ee a) = cellIdx l v w ∧ Near ρ (s - ee a) w ∧ ¬Flipped l v ω w := by
    intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw
    refine ⟨(hN' w h1).1, (hN' w h1).2, ?_⟩
    unfold Flipped
    rw [← (hN' w h1).1, hcell]
    exact h2
  have hκ2 : 1 ≤ κ ^ 2 * (l : ℝ) ^ 2 := by nlinarith
  have hQc : (ρ : ℝ) ^ 3 / 2 ≤ Q.card := by
    have h1 : N.card - (ω (cellIdx l v s)).2.card ≤ Q.card := Finset.le_card_sdiff _ _
    have h2 : (N.card : ℝ) ≤ Q.card + (ω (cellIdx l v s)).2.card := by
      have : N.card ≤ Q.card + (ω (cellIdx l v s)).2.card := by omega
      exact_mod_cast this
    have h3 : (ρ : ℝ) ^ 3 ≤ N.card := by exact_mod_cast hN
    linarith
  have hSc : (S.card : ℝ) ≤ 8 * (l : ℝ) ^ 3 := by
    have h1 : S ⊆ fullCell l v (cellIdx l v s) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
    have h2 := (Finset.card_le_card h1).trans (card_fullCell l (by omega) (by omega) v s).2
    have h3 : (S.card : ℝ) ≤ (2 * (l : ℝ)) ^ 3 := by exact_mod_cast h2
    linarith [mul_pow (2 : ℝ) (l : ℝ) 3]
  have h := mean_average S Q (fun y => amplAt l v Y g ω y) (amplAt l v Y g ω (s - ee a)) ((ρ : ℝ) ^ 3 / 2)
    (8 * (l : ℝ) ^ 3) (by positivity) hQc hSc
  have e1 : ∑ w ∈ Q, ‖amplAt l v Y g ω w - amplAt l v Y g ω (s - ee a)‖ ^ 2 ≤ mean_row ρ l v Y g ω (s - ee a) := by
    unfold mean_row
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => sq_nonneg _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ w hw).1, (hQ w hw).2.1, hz, (hQ w hw).2.2⟩
  have e2 : ∑ w ∈ Q, ∑ y ∈ S, ‖amplAt l v Y g ω y - amplAt l v Y g ω w‖ ^ 2 ≤
      ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then mean_row (2 * l) l v Y g ω w else 0 := by
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (s := Q) (fun w hw => ?_) fun _ _ _ => mean_row_nonneg _ _ _ _ _ _ _)
    · unfold mean_row
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hy).2
      have h4 : cellIdx l v w = cellIdx l v y := (hQ w hw).1.symm.trans (hcell.trans h1.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, near_of_same_cell l (by omega) (by omega) v w y h4,
        (hQ w hw).2.2, h2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood, (hQ w hw).1.symm.trans hcell⟩
  rw [← Finset.sum_filter]
  refine h.trans ?_
  have f1 : 2 * (8 * (l : ℝ) ^ 3) / ((ρ : ℝ) ^ 3 / 2) = 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 := by ring
  have f2 : 2 / ((ρ : ℝ) ^ 3 / 2) = 4 / (ρ : ℝ) ^ 3 := by ring
  rw [f1, f2]
  gcongr

open Classical in
/-- **Step 2**: the sum over the flipped sites `s` for one label. -/
private lemma mean_shift_bound {L : ℕ} [NeZero L]
    (κ : ℝ) (l ρ : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hL : 2 * l ≤ L) (hκl : 1 ≤ κ * l) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3)
    (ω : T3 L → Label (T3 L)) :
    (∑ s, if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) ≤
      32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * errPair ρ l v Y g ω +
        8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3 *
          errPair (2 * l) l v Y g ω := by
  have hκ2 : 1 ≤ κ ^ 2 * (l : ℝ) ^ 2 := by nlinarith
  have hE : ∀ r, errPair r l v Y g ω = ∑ x, mean_row r l v Y g ω x := fun r => rfl
  have hcount : ∀ w, ((Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s).card : ℝ) ≤
      2 * κ ^ 2 * (l : ℝ) ^ 2 := by
    intro w
    rcases (Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s).eq_empty_or_nonempty
      with h | ⟨s, hs⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨⟨-, hB⟩, hsc⟩ := (Finset.mem_filter.mp hs).2
      have hsub : (Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s) ⊆
          (ω (cellIdx l v w)).2 := by
        intro t ht
        obtain ⟨⟨h1, -⟩, h2⟩ := (Finset.mem_filter.mp ht).2
        rw [h2]
        exact h1
      have h1 : ((Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s).card : ℝ) ≤
          (ω (cellIdx l v w)).2.card := by exact_mod_cast Finset.card_le_card hsub
      rw [hsc] at h1
      rw [hsc]
      linarith
  have hfar : ∑ s, (∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
      mean_row (2 * l) l v Y g ω w else 0) ≤ 2 * κ ^ 2 * (l : ℝ) ^ 2 * errPair (2 * l) l v Y g ω := by
    rw [Finset.sum_comm, hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount w) (mean_row_nonneg _ _ _ _ _ _ _)
  have hnear : ∑ s, mean_row ρ l v Y g ω (s - ee a) = errPair ρ l v Y g ω :=
    Equiv.sum_comp (Equiv.subRight (ee a : T3 L)) fun x => mean_row ρ l v Y g ω x
  calc _ ≤ ∑ s, (32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 3 * ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0) :=
        Finset.sum_le_sum fun s _ => mean_one_site κ l ρ v Y g a hL hκl hρ hρl hsmall ω s
    _ = 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * errPair ρ l v Y g ω +
        4 / (ρ : ℝ) ^ 3 * ∑ s, (∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnear]
    _ ≤ 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * errPair ρ l v Y g ω +
        4 / (ρ : ℝ) ^ 3 * (2 * κ ^ 2 * (l : ℝ) ^ 2 * errPair (2 * l) l v Y g ω) := by gcongr
    _ = _ := by ring

/-- **Steps 1 and 2**: the integral for fixed positions of the other holes. -/
private lemma mean_integral_le_pairs {L : ℕ} [NeZero L]
    (κ : ℝ) (l ρ : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hl : 5 ≤ l) (hL : 2 * l ≤ L)
    (hκl : 1 ≤ κ * l) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3)
    (hnear : Integrable (fun ω => errPair ρ l v Y g ω) (allMeasure _ _))
    (hfar : Integrable (fun ω => errPair (2 * l) l v Y g ω) (allMeasure _ _)) :
    Integrable (fun ω => errMean κ l v Y g a ω) (allMeasure _ _) ∧
      (∫ ω, errMean κ l v Y g a ω ∂allMeasure _ _) ≤
        32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 *
            (∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _) +
          8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3 *
            (∫ ω, errPair (2 * l) l v Y g ω ∂allMeasure _ _) := by
  classical
  let A : ℝ := 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3
  let B : ℝ := 8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3
  let F : (T3 L → Label (T3 L)) → ℝ :=
    fun ω => A * errPair ρ l v Y g ω + B * errPair (2 * l) l v Y g ω
  have hFi : Integrable F (allMeasure _ _) :=
    (hnear.const_mul A).add (hfar.const_mul B)
  have hdom (ω : T3 L → Label (T3 L)) :
      (∑ s, if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) ≤
        F ω :=
    mean_shift_bound κ l ρ v Y g a hL hκl hρ hρl hsmall ω
  have hnn (s : T3 L) (ω : T3 L → Label (T3 L)) :
      0 ≤ if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0 := by
    split_ifs
    · exact mean_phi_nonneg κ l v Y g a s ω
    · exact le_rfl
  have hm (s : T3 L) :
      Measurable
        (fun ω => if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) := by
    exact Measurable.ite
      (measurable_flips
        (fun C : T3 L → Finset (T3 L) => s ∈ C (cellIdx l v s)))
      (mean_measurable_phi κ l v Y g a s)
      measurable_const
  have hterm (s : T3 L) :
      Integrable
        (fun ω => if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
        (allMeasure _ _) := by
    refine hFi.mono' (hm s).aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn s ω)]
    exact
      (Finset.single_le_sum
        (fun t _ => hnn t ω) (Finset.mem_univ s)).trans (hdom ω)
  have hshift (s : T3 L) :=
    label_shift l v s (mean_phi κ l v Y g a s)
      (mean_phi_nonneg κ l v Y g a s) (hterm s)
  have hsource :=
    mean_integrate_finset (allMeasure (T3 L) (T3 L)) Finset.univ
      (fun s ω => if ¬Flipped l v ω s then
        mean_phi κ l v Y g a s (addFlip l v ω s) else 0)
      (fun s _ => (hshift s).1)
  have hright :=
    mean_integrate_finset (allMeasure (T3 L) (T3 L)) Finset.univ
      (fun s ω => if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
      (fun s _ => hterm s)
  have hL2 : 2 ≤ L := by omega
  have heqfun :
      (fun ω => errMean κ l v Y g a ω) =
        (fun ω => ∑ s : T3 L, if ¬Flipped l v ω s then
          mean_phi κ l v Y g a s (addFlip l v ω s) else 0) :=
    funext (fun ω => mean_errMean_eq κ l v Y g a hL2 ω)
  have hmean : Integrable (fun ω => errMean κ l v Y g a ω) (allMeasure _ _) := by
    rw [heqfun]
    exact hsource.1
  refine ⟨hmean, ?_⟩
  calc
    (∫ ω, errMean κ l v Y g a ω ∂allMeasure _ _) =
        ∑ s : T3 L, ∫ ω,
          (if ¬Flipped l v ω s then
            mean_phi κ l v Y g a s (addFlip l v ω s) else 0)
          ∂allMeasure _ _ := by
      rw [heqfun]
      exact hsource.2
    _ = ∑ s : T3 L, ∫ ω,
          (if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
          ∂allMeasure _ _ := by
      apply Finset.sum_congr rfl
      intro s hs
      exact (hshift s).2
    _ = ∫ ω, (∑ s : T3 L,
          if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
          ∂allMeasure _ _ := hright.2.symm
    _ ≤ ∫ ω, F ω ∂allMeasure _ _ :=
      integral_mono hright.1 hFi hdom
    _ = 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 *
          (∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _) +
        8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3 *
          (∫ ω, errPair (2 * l) l v Y g ω ∂allMeasure _ _) := by
      dsimp [F]
      rw [integral_add (hnear.const_mul A) (hfar.const_mul B),
        integral_const_mul, integral_const_mul]

end WeakExchange.Flex
