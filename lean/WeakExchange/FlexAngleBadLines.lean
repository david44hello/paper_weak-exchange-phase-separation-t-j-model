-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardTexture.Angle.BadLines to rectangular meshes with variable cell lengths.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexAngleGeometry
public import WeakExchange.FlexAngleDefs

/-! # Good lines (Step 1 in the proof of Proposition A.2) -/

@[expose] public section

noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable [Mesh] {L : ℕ} [NeZero L]

/-- On a good line no site is flipped, and all sites with distance more than `2b` from the two walls of their cell that are
perpendicular to the line are isolated. -/
def GoodLine (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (I c : T3 L) : Prop :=
  (∀ i < lenA l I a + lenB l I a, ¬Flipped l v ω (sh a i c)) ∧
    (∀ i, 2 * b ≤ i → i + 2 * b < lenA l I a → Isolated b l v Y ω (sh a i c)) ∧
    ∀ i, 2 * b ≤ i → i + 2 * b < lenB l I a → Isolated b l v Y ω (sh a (lenA l I a + i) c)

omit [Mesh] in
private lemma val_add_int (t : ZMod L) (u : ℤ) (h0 : 0 ≤ (t.val : ℤ) + u) (h1 : (t.val : ℤ) + u < (L : ℤ)) :
    ((t + (u : ZMod L)).val : ℤ) = (t.val : ℤ) + u := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
  have hmL : m < L := by omega
  have h2 : (((t.val : ℤ) + u : ℤ) : ZMod L) = ((m : ℤ) : ZMod L) := by rw [hm]
  rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
  rw [h2, ZMod.val_natCast_of_lt hmL]
  exact hm.symm

private lemma pos_shift (b l : ℕ) (hl : 1 ≤ l) (v x J : T3 L) (hJ : ValidCell l J) (u : Fin 3 → ℤ)
    (hu : ∀ j, |u j| ≤ ((2 * b : ℕ) : ℤ))
    (h : ∀ j : Fin 3, leftEnd l L j.val (J j).val + 2 * b ≤ (x j - v j).val ∧
      (x j - v j).val + 2 * b < leftEnd l L j.val (J j).val + lenCell l L j.val (J j).val) :
    cellIdx l v (x + fun j => (u j : ZMod L)) = J := by
  refine (ValidCell.cellIdx_eq_iff l hl v _ J hJ).2 fun j => ?_
  have hend := Mesh.end_le l L j.val (J j).val (hJ j)
  obtain ⟨h1, h2⟩ := h j
  obtain ⟨h3, h4⟩ := abs_le.1 (hu j)
  have e : (x + fun j => (u j : ZMod L)) j - v j = (x j - v j) + (u j : ZMod L) :=
    add_sub_right_comm (x j) (u j : ZMod L) (v j)
  rw [e]
  generalize leftEnd l L j.val (J j).val = r at h1 h2 hend ⊢
  have hv := val_add_int (x j - v j) (u j) (by omega) (by omega)
  constructor <;> omega

/-- A site far from the walls of its cell and far from the flipped sites is isolated. -/
private lemma iso_of (b l : ℕ) (hl : 1 ≤ l) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (J y : T3 L)
    (hJ : ValidCell l J) (hY : ∀ z ∈ Y, cellIdx l v z ≠ J)
    (hpos : ∀ j : Fin 3, leftEnd l L j.val (J j).val + 2 * b ≤ (y j - v j).val ∧
      (y j - v j).val + 2 * b < leftEnd l L j.val (J j).val + lenCell l L j.val (J j).val)
    (hB : ∀ z ∈ (ω J).2, ∀ u : Fin 3 → ℤ, (∀ j, |u j| ≤ ((2 * b : ℕ) : ℤ)) → z ≠ y + fun j => (u j : ZMod L)) :
    Isolated b l v Y ω y := by
  have hy : cellIdx l v y = J := (ValidCell.cellIdx_eq_iff l hl v y J hJ).2 fun j => by
    obtain ⟨h1, h2⟩ := hpos j
    constructor <;> omega
  unfold Isolated
  intro z hz
  obtain ⟨u, hu, hzu⟩ := hz
  have hc : cellIdx l v z = J := by
    rw [hzu]
    exact pos_shift b l hl v y J hJ u hu hpos
  refine ⟨by rw [hc, hy], fun hzY => hY z hzY hc, fun _ hf => ?_⟩
  unfold Flipped at hf
  rw [hc] at hf
  exact hB z hf u hu hzu

omit [Mesh] [NeZero L] in
private lemma sh_ne (a : Fin 3) (i : ℕ) (c : T3 L) (j : Fin 3) (hj : j ≠ a) : sh a i c j = c j := by
  simp [sh, hj]

omit [NeZero L] in
private lemma nxt_other (l : ℕ) (I : T3 L) (a j : Fin 3) (hj : j ≠ a) : nxtCell l I a j = I j := by
  exact Function.update_of_ne hj _ _

/-- The condition of the text for a good line implies `GoodLine`. -/
private lemma good_of (b l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3) (I : T3 L) (hI : ValidCell l I)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ nxtCell l I a) (c : T3 L) (hc : c ∈ cross l v I a)
    (hedge : ∀ j, j ≠ a → leftEnd l L j.val (I j).val + 2 * b ≤ (c j - v j).val ∧
      (c j - v j).val + 2 * b < leftEnd l L j.val (I j).val + lenCell l L j.val (I j).val)
    (hfar : ∀ z, (z ∈ (ω I).2 ∨ z ∈ (ω (nxtCell l I a)).2) → ∀ u : Fin 3 → ℤ,
      (∀ j, |u j| ≤ ((2 * b : ℕ) : ℤ)) → (∀ j, j ≠ a → z j = c j + (u j : ZMod L)) → False) :
    GoodLine b l v Y ω a I c := by
  have hN : ValidCell l (nxtCell l I a) := valid_nxt l hl (by omega) I a hI
  have hz0 : ∀ i, (sh a i c ∈ (ω I).2 ∨ sh a i c ∈ (ω (nxtCell l I a)).2) → False := by
    intro i hz
    refine hfar _ hz (fun _ => 0) (fun j => ?_) (fun j hj => ?_)
    · show |(0 : ℤ)| ≤ ((2 * b : ℕ) : ℤ)
      rw [abs_zero]
      exact Int.natCast_nonneg _
    · show sh a i c j = c j + ((0 : ℤ) : ZMod L)
      rw [sh_ne a i c j hj, Int.cast_zero, add_zero]
  have hz1 : ∀ i z, (z ∈ (ω I).2 ∨ z ∈ (ω (nxtCell l I a)).2) → ∀ u : Fin 3 → ℤ,
      (∀ j, |u j| ≤ ((2 * b : ℕ) : ℤ)) → z ≠ sh a i c + fun j => (u j : ZMod L) := by
    intro i z hz u hu he
    refine hfar z hz u hu fun j hj => ?_
    have h1 : z j = sh a i c j + (u j : ZMod L) := congrFun he j
    rw [h1, sh_ne a i c j hj]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hf
    unfold Flipped at hf
    by_cases h : i < lenA l I a
    · rw [(pos_first l hl hL v I a hI c hc i h).1] at hf
      exact hz0 i (Or.inl hf)
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [(pos_second l hl hL v I a hI c hc i' (by omega)).1] at hf
      exact hz0 _ (Or.inr hf)
  · intro i h1 h2
    obtain ⟨p1, p2⟩ := pos_first l hl hL v I a hI c hc i (by omega)
    refine iso_of b l hl v Y ω I _ hI (fun z hz => (hY z hz).1) (fun j => ?_)
      (fun z hz u hu => hz1 i z (Or.inl hz) u hu)
    by_cases hj : j = a
    · rw [hj]
      have h3 := (ValidCell.cellIdx_eq_iff l hl v _ I hI).1 p1 a
      unfold cellPos at p2
      rw [p1] at p2
      unfold lenA at h2
      constructor <;> omega
    · rw [sh_ne a i c j hj]
      exact hedge j hj
  · intro i h1 h2
    obtain ⟨p1, p2⟩ := pos_second l hl hL v I a hI c hc i (by omega)
    refine iso_of b l hl v Y ω (nxtCell l I a) _ hN (fun z hz => (hY z hz).2) (fun j => ?_)
      (fun z hz u hu => hz1 _ z (Or.inr hz) u hu)
    by_cases hj : j = a
    · rw [hj]
      have h3 := (ValidCell.cellIdx_eq_iff l hl v _ (nxtCell l I a) hN).1 p1 a
      unfold cellPos at p2
      rw [p1] at p2
      unfold lenB at h2
      constructor <;> omega
    · rw [sh_ne a _ c j hj, nxt_other l I a j hj]
      exact hedge j hj

/-! ### Counting -/

omit [Mesh] in
private lemma card_inj {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β) (h1 : ∀ x ∈ s, f x ∈ t)
    (h2 : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : s.card ≤ t.card := by
  classical
  have h3 : (s.image f).card = s.card :=
    Finset.card_image_of_injOn fun x hx y hy h => h2 x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) h
  rw [← h3]
  exact Finset.card_le_card (Finset.image_subset_iff.2 h1)

omit [Mesh] in
private lemma third (a : Fin 3) : ∃ j k : Fin 3, j ≠ a ∧ k ≠ a ∧ ∀ m, m = a ∨ m = j ∨ m = k := by
  revert a
  decide

omit [Mesh] in
private lemma val_eq (x y w : ZMod L) (h : (x - w).val = (y - w).val) : x = y :=
  sub_left_inj.1 (ZMod.val_injective L h)

private lemma cross_mem (l : ℕ) (v I : T3 L) (a : Fin 3) (c : T3 L) (hc : c ∈ cross l v I a) :
    cellIdx l v c = I ∧ cellPos l v a c = 0 := by
  classical
  unfold cross at hc
  simp only [Finset.mem_filter] at hc
  exact hc.2

/-- A line is determined by the two coordinates in the other directions. -/
private lemma cross_inj (l : ℕ) (hl : 1 ≤ l) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (j k : Fin 3)
    (h3 : ∀ m, m = a ∨ m = j ∨ m = k) (c c' : T3 L) (hc : c ∈ cross l v I a) (hc' : c' ∈ cross l v I a)
    (e1 : c j = c' j) (e2 : c k = c' k) : c = c' := by
  have key : c a = c' a := by
    obtain ⟨p1, p2⟩ := cross_mem l v I a c hc
    obtain ⟨q1, q2⟩ := cross_mem l v I a c' hc'
    have a1 := ((ValidCell.cellIdx_eq_iff l hl v c I hI).1 p1 a).1
    have a2 := ((ValidCell.cellIdx_eq_iff l hl v c' I hI).1 q1 a).1
    unfold cellPos at p2 q2
    rw [p1] at p2
    rw [q1] at q2
    exact val_eq (c a) (c' a) (v a) (by omega)
  funext m
  rcases h3 m with h | h | h
  · rw [h]
    exact key
  · rw [h]
    exact e1
  · rw [h]
    exact e2

open Classical in
/-- The lines near a wall of the cell in the direction `j`. -/
private def edgeS (b l : ℕ) (v I : T3 L) (a j : Fin 3) : Finset (T3 L) :=
  (cross l v I a).filter fun c => ¬(leftEnd l L j.val (I j).val + 2 * b ≤ (c j - v j).val ∧
    (c j - v j).val + 2 * b < leftEnd l L j.val (I j).val + lenCell l L j.val (I j).val)

open Classical in
/-- The lines near the site `z`. -/
private def nearS (b l : ℕ) (v I : T3 L) (a : Fin 3) (z : T3 L) : Finset (T3 L) :=
  (cross l v I a).filter fun c => ∃ u : Fin 3 → ℤ, (∀ m, |u m| ≤ ((2 * b : ℕ) : ℤ)) ∧
    ∀ m, m ≠ a → z m = c m + (u m : ZMod L)

private lemma mem_edgeS (b l : ℕ) (v I : T3 L) (a j : Fin 3) (c : T3 L) :
    c ∈ edgeS b l v I a j ↔ c ∈ cross l v I a ∧ ¬(leftEnd l L j.val (I j).val + 2 * b ≤ (c j - v j).val ∧
      (c j - v j).val + 2 * b < leftEnd l L j.val (I j).val + lenCell l L j.val (I j).val) := by
  classical
  unfold edgeS
  simp only [Finset.mem_filter]

private lemma mem_nearS (b l : ℕ) (v I : T3 L) (a : Fin 3) (z c : T3 L) :
    c ∈ nearS b l v I a z ↔ c ∈ cross l v I a ∧ ∃ u : Fin 3 → ℤ, (∀ m, |u m| ≤ ((2 * b : ℕ) : ℤ)) ∧
      ∀ m, m ≠ a → z m = c m + (u m : ZMod L) := by
  classical
  unfold nearS
  simp only [Finset.mem_filter]

private lemma edge_card (b l : ℕ) (hl : 1 ≤ l) (hb : 4 * b ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I)
    (j k : Fin 3) (h3 : ∀ m, m = a ∨ m = j ∨ m = k) :
    (edgeS b l v I a j).card ≤ 4 * b * (2 * l) := by
  have hband : 2 * b ≤ lenCell l L j.val (I j).val :=
    le_trans (by omega : 2 * b ≤ l) (Mesh.bound l L j.val (I j).val hl (by omega)).1
  have hlen : lenCell l L k.val (I k).val ≤ 2 * l := (len_bounds l hl (by omega) I k hI).2.1
  have hT : ((Finset.range (2 * b) ∪ Finset.Ico (lenCell l L j.val (I j).val - 2 * b) (lenCell l L j.val (I j).val)) ×ˢ
      Finset.range (2 * l)).card ≤ 4 * b * (2 * l) := by
    rw [Finset.card_product, Finset.card_range]
    refine Nat.mul_le_mul_right _ ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Nat.card_Ico, Nat.sub_sub_self hband]
    omega
  refine (card_inj _ _ (fun c : T3 L =>
    ((c j - v j).val - leftEnd l L j.val (I j).val, (c k - v k).val - leftEnd l L k.val (I k).val)) ?_ ?_).trans hT
  · intro c hc
    obtain ⟨hcS, hcE⟩ := (mem_edgeS b l v I a j c).1 hc
    have hcell := (ValidCell.cellIdx_eq_iff l hl v c I hI).1 (cross_mem l v I a c hcS).1
    obtain ⟨a1, a2⟩ := hcell j
    obtain ⟨a3, a4⟩ := hcell k
    have g1 : (c j - v j).val - leftEnd l L j.val (I j).val < 2 * b ∨
        (lenCell l L j.val (I j).val - 2 * b ≤ (c j - v j).val - leftEnd l L j.val (I j).val ∧
          (c j - v j).val - leftEnd l L j.val (I j).val < lenCell l L j.val (I j).val) := by omega
    have g2 : (c k - v k).val - leftEnd l L k.val (I k).val < 2 * l := by omega
    exact Finset.mem_product.2
      ⟨Finset.mem_union.2 (g1.imp (fun h => Finset.mem_range.2 h) (fun h => Finset.mem_Ico.2 h)),
        Finset.mem_range.2 g2⟩
  · intro c hc c' hc' he
    have hcS := ((mem_edgeS b l v I a j c).1 hc).1
    have hcS' := ((mem_edgeS b l v I a j c').1 hc').1
    have hcell := (ValidCell.cellIdx_eq_iff l hl v c I hI).1 (cross_mem l v I a c hcS).1
    have hcell' := (ValidCell.cellIdx_eq_iff l hl v c' I hI).1 (cross_mem l v I a c' hcS').1
    have e1 : (c j - v j).val - leftEnd l L j.val (I j).val = (c' j - v j).val - leftEnd l L j.val (I j).val :=
      congrArg Prod.fst he
    have e2 : (c k - v k).val - leftEnd l L k.val (I k).val = (c' k - v k).val - leftEnd l L k.val (I k).val :=
      congrArg Prod.snd he
    have a1 := (hcell j).1
    have a2 := (hcell k).1
    have a3 := (hcell' j).1
    have a4 := (hcell' k).1
    exact cross_inj l hl v I a hI j k h3 c c' hcS hcS' (val_eq _ _ (v j) (by omega))
      (val_eq _ _ (v k) (by omega))

private lemma near_card (b l : ℕ) (hl : 1 ≤ l) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I)
    (j k : Fin 3) (hj : j ≠ a) (hk : k ≠ a) (h3 : ∀ m, m = a ∨ m = j ∨ m = k) (z : T3 L) :
    (nearS b l v I a z).card ≤ (4 * b + 1) ^ 2 := by
  classical
  have hT : ((Finset.Icc (-((2 * b : ℕ) : ℤ)) ((2 * b : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((2 * b : ℕ) : ℤ)) ((2 * b : ℕ) : ℤ)).image fun p : ℤ × ℤ =>
        (z j - (p.1 : ZMod L), z k - (p.2 : ZMod L))).card ≤ (4 * b + 1) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    have h : (((2 * b : ℕ) : ℤ) + 1 - -((2 * b : ℕ) : ℤ)).toNat = 4 * b + 1 := by omega
    exact Nat.le_of_eq (by rw [Finset.card_product, Int.card_Icc, h, pow_two])
  refine (card_inj _ _ (fun c : T3 L => (c j, c k)) ?_ ?_).trans hT
  · intro c hc
    obtain ⟨_, u, hu, he⟩ := (mem_nearS b l v I a z c).1 hc
    refine Finset.mem_image.2 ⟨(u j, u k), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 (abs_le.1 (hu j)), Finset.mem_Icc.2 (abs_le.1 (hu k))⟩, ?_⟩
    have e1 : z j - (u j : ZMod L) = c j := by rw [he j hj, add_sub_cancel_right]
    have e2 : z k - (u k : ZMod L) = c k := by rw [he k hk, add_sub_cancel_right]
    exact Prod.ext e1 e2
  · intro c hc c' hc' he
    exact cross_inj l hl v I a hI j k h3 c c' ((mem_nearS b l v I a z c).1 hc).1
      ((mem_nearS b l v I a z c').1 hc').1 (congrArg Prod.fst he) (congrArg Prod.snd he)

open Classical in
/-- The count of the bad lines in the natural numbers. -/
private lemma bad_card (b l : ℕ) (hl : 1 ≤ l) (hb : 4 * b ≤ l) (hL : 2 * l ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3) (I : T3 L) (hI : ValidCell l I)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ nxtCell l I a) :
    ((cross l v I a).filter fun c => ¬GoodLine b l v Y ω a I c).card ≤
      (4 * b * (2 * l) + 4 * b * (2 * l)) +
        ((ω I).2.card + (ω (nxtCell l I a)).2.card) * (4 * b + 1) ^ 2 := by
  obtain ⟨j, k, hj, hk, h3⟩ := third a
  have h3' : ∀ m, m = a ∨ m = k ∨ m = j := fun m => (h3 m).imp id Or.symm
  have hsub : ((cross l v I a).filter fun c => ¬GoodLine b l v Y ω a I c) ⊆
      (edgeS b l v I a j ∪ edgeS b l v I a k) ∪
        ((ω I).2 ∪ (ω (nxtCell l I a)).2).biUnion fun z => nearS b l v I a z := by
    intro c hc
    obtain ⟨hcS, hbad⟩ := Finset.mem_filter.1 hc
    by_contra hn
    refine hbad (good_of b l hl hL v Y ω a I hI hY c hcS (fun m hm => ?_) (fun z hz u hu he => ?_))
    · rcases h3 m with h | h | h
      · exact absurd h hm
      · rw [h]
        by_contra hcon
        exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_edgeS b l v I a j c).2 ⟨hcS, hcon⟩)))
      · rw [h]
        by_contra hcon
        exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_edgeS b l v I a k c).2 ⟨hcS, hcon⟩)))
    · exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨z, Finset.mem_union.2 hz, (mem_nearS b l v I a z c).2 ⟨hcS, u, hu, he⟩⟩))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (edge_card b l hl hb hL v I a hI j k h3) (edge_card b l hl hb hL v I a hI k j h3'))
  · exact (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => near_card b l hl v I a hI j k hj hk h3 z).trans
      (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))

open Classical in
/-- **Step 1.** Almost all lines are good, because a flipped site is near at most `(4b+1)²` lines. -/
theorem bad_lines (κ : ℝ) (b l : ℕ) (hl : 1 ≤ l) (hb : 4 * b ≤ l) (hL : 4 * l ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3) (I : T3 L) (hI : ValidCell l I) (hw : WeakWall κ l v Y ω I (nxtCell l I a)) :
    (((cross l v I a).filter fun c => ¬GoodLine b l v Y ω a I c).card : ℝ) ≤
      2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 + 16 * b * l := by
  have hL2 : 2 * l ≤ L := by omega
  obtain ⟨hY, w1, w2, _⟩ := hw
  have hcard := bad_card b l hl hb hL2 v Y ω a I hI hY
  have hR : (((cross l v I a).filter fun c => ¬GoodLine b l v Y ω a I c).card : ℝ) ≤
      (4 * (b : ℝ) * (2 * (l : ℝ)) + 4 * (b : ℝ) * (2 * (l : ℝ))) +
        (((ω I).2.card : ℝ) + ((ω (nxtCell l I a)).2.card : ℝ)) * (4 * (b : ℝ) + 1) ^ 2 := by
    exact_mod_cast hcard
  have hq : 0 ≤ (4 * (b : ℝ) + 1) ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_right (add_le_add w1 w2) hq
  calc (((cross l v I a).filter fun c => ¬GoodLine b l v Y ω a I c).card : ℝ)
      ≤ (4 * (b : ℝ) * (2 * (l : ℝ)) + 4 * (b : ℝ) * (2 * (l : ℝ))) +
        (((ω I).2.card : ℝ) + ((ω (nxtCell l I a)).2.card : ℝ)) * (4 * (b : ℝ) + 1) ^ 2 := hR
    _ ≤ (4 * (b : ℝ) * (2 * (l : ℝ)) + 4 * (b : ℝ) * (2 * (l : ℝ))) +
        (κ ^ 2 * (l : ℝ) ^ 2 + κ ^ 2 * (l : ℝ) ^ 2) * (4 * (b : ℝ) + 1) ^ 2 := add_le_add le_rfl hm
    _ = 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 + 16 * b * l := by ring

end WeakExchange.Flex
