-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the mesh-dependent results of HubbardTexture.Angle.WallSum to rectangular partitions.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexAngleDefs
public import WeakExchange.FlexAngleGeometry
public import WeakExchange.FlexAngleBadLines
public import WeakExchange.FlexAngleWallBound
import all HubbardTexture.Angle.WallSum
public import HubbardTexture.Angle.WallBound

/-! # The potential at one wall: the sum over the sites between the two planes -/

@[expose] public section

noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable [Mesh] {L : ℕ} [NeZero L]

variable {δ κ : ℝ} {b l M : ℕ} {v : T3 L} {Y : Finset (T3 L)} {ω : T3 L → Label (T3 L)} {a : Fin 3} {I : T3 L}
  {g : T3 L → Cfg (T3 L) → ℂ}

/-- The average of `m` over the good lines in one cell (`ϱ₅`). -/
private lemma lineAvg_le (h : Sizes δ κ b l M L) {G : Finset (T3 L)} {q m : ℕ} (J x₀ : T3 L) (hx₀ : cellIdx l v x₀ = J)
    (hQ : Quiet κ l v Y ω J)
    (hinj : ∀ c ∈ G, ∀ c' ∈ G, ∀ i < m, ∀ i' < m, sh a (q + i) c = sh a (q + i') c' → c = c' ∧ i = i')
    (hT : ∀ c ∈ G, ∀ i < m, cellIdx l v (sh a (q + i) c) = J ∧ ¬Flipped l v ω (sh a (q + i) c) ∧
      cellIdx l v (sh a (q + i) c + ee a) = J ∧ cellIdx l v (sh a (q + i) c - ee a) = J ∧
      ¬Flipped l v ω (sh a (q + i) c + ee a) ∧ ¬Flipped l v ω (sh a (q + i) c - ee a))
    (hc : (1 - δ ^ 2) * (fullCell l v J).card ≤ (G.card : ℝ) * m) :
    ‖lineAvg l v Y g a ω G q m‖ ^ 2 ≤
      64 / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, meanAt κ l v Y g a ω s +
      64 / ((fullCell l v J).card : ℝ) ^ 3 * ∑ s ∈ fullCell l v J, selfAt l v Y g a ω s +
      64 * δ ^ 2 / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, weightAt κ l v Y g ω s +
      1 / ((G.card : ℝ) * m) * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s := by
  classical
  set e : T3 L × ℕ → T3 L := fun r => sh a (q + r.2) r.1
  have he : Set.InjOn e (G ×ˢ Finset.range m : Finset (T3 L × ℕ)) := by
    rintro ⟨c, i⟩ hr ⟨c', i'⟩ hr' hee
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hr hr'
    obtain ⟨h1, h2⟩ := hinj c hr.1 c' hr'.1 i hr.2 i' hr'.2 hee
    rw [h1, h2]
  set T : Finset (T3 L) := (G ×ˢ Finset.range m).image e
  have hTc : T.card = G.card * m := by
    rw [Finset.card_image_of_injOn he, Finset.card_product, Finset.card_range]
  have hcm := cell_mean κ l h.hl (by have := h.hL; omega) h.hκ h.hκ1 v Y g a ω J x₀ hx₀ hQ T (fun s hs => by
    obtain ⟨⟨c, i⟩, hr, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hr
    exact hT c h1 i (Finset.mem_range.1 h2)) (δ ^ 2) (by have := h.hδ1; have := h.hδ; nlinarith)
    (by rw [hTc]; push_cast; exact hc)
  have e1 : lineAvg l v Y g a ω G q m = (∑ s ∈ T, meanM l v Y g ω a s) / (T.card : ℂ) := by
    rw [Finset.sum_image he, Finset.sum_product, hTc]
    unfold lineAvg
    push_cast
    rfl
  rw [e1]
  refine hcm.trans (le_of_eq ?_)
  rw [hTc]
  push_cast
  rfl

omit [Mesh] [NeZero L] in
/-- The number of good lines. -/
private lemma good_count (h : Sizes δ κ b l M L) {bad N Gc : ℝ} (hN : (l : ℝ) ^ 2 ≤ N)
    (hbad : bad ≤ 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 + 16 * b * l) (hG : N = Gc + bad) :
    (1 - δ ^ 2 + 4 * b / l) * N ≤ Gc := by
  have hl : (0 : ℝ) < l := by have := h.hl; positivity
  have h1 := mul_le_mul_of_nonneg_right h.hε (show (0 : ℝ) ≤ (l : ℝ) ^ 2 by positivity)
  have e1 : (2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 + 20 * b / l) * (l : ℝ) ^ 2 =
      2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 + 20 * b * l := by field_simp
  have e2 : (δ ^ 2 - 4 * b / l) * (l : ℝ) ^ 2 = δ ^ 2 * (l : ℝ) ^ 2 - 4 * b * l := by field_simp
  have h2 : bad ≤ (δ ^ 2 - 4 * b / l) * (l : ℝ) ^ 2 := by
    rw [e2]; rw [e1] at h1; linarith
  have h3 : 0 ≤ δ ^ 2 - 4 * b / l := by
    have := h.hε
    have h4 : 0 ≤ 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 := by positivity
    have h5 : 20 * (b : ℝ) / l = 5 * (4 * b / l) := by ring
    have h6 : 0 ≤ 4 * (b : ℝ) / l := by positivity
    linarith
  have h4 : bad ≤ (δ ^ 2 - 4 * b / l) * N := h2.trans (mul_le_mul_of_nonneg_left hN h3)
  have e3 : (1 - δ ^ 2 + 4 * b / l) * N = N - (δ ^ 2 - 4 * b / l) * N := by ring
  rw [e3]
  linarith

/-- A difference of `m` at two neighbours on a good line, with the weight for the wall behind the cell. -/
private lemma grad_first (h : Sizes δ κ b l M L) (hI : ValidCell l I) {G : Finset (T3 L)} (hG : G ⊆ cross l v I a)
    (hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c) :
    ∑ c ∈ G, ∑ i ∈ Finset.range (lenA l I a - 4 * b - 1), ((i : ℝ) + 1) / (lenA l I a - 4 * b : ℕ) *
        ‖meanM l v Y g ω a (sh a (2 * b + i + 1) c) - meanM l v Y g ω a (sh a (2 * b + i) c)‖ ^ 2 ≤
      ∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x := by
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  have hl := h.hl
  have hL := h.hL
  have hM := h.hM
  have hMl := h.hMl
  refine le_trans (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi => ?_)
    (sum_first_le (by omega) (by omega) hI (fun x => wtR b l v a x * gradAt b l v Y g ω a x)
      (fun x => mul_nonneg (weights b l v a x).1 (gradAt_nonneg b l v Y g ω a x)) hG (q := 2 * b)
      (m := lenA l I a - 4 * b - 1) (by omega))
  have hi := Finset.mem_range.1 hi
  obtain ⟨p1, p2⟩ := pos_first l (by omega) (by omega) v I a hI c (hG hc) (2 * b + i) (by omega)
  have hg := hGood c hc
  refine le_of_eq ?_
  unfold wtR gradAt
  rw [p1, p2, sh_add_ee, ite_eq_left ⟨by omega, by omega⟩,
    ite_eq_left ⟨hg.1 _ (by omega), hg.1 _ (by omega), hg.2.1 _ (by omega) (by omega), hg.2.1 _ (by omega) (by omega)⟩]
  have : 2 * b + i - 2 * b = i := by omega
  rw [this]

/-- The same in the second cell, with the weight for the wall before the cell. -/
private lemma grad_second (h : Sizes δ κ b l M L) (hI : ValidCell l I) {G : Finset (T3 L)} (hG : G ⊆ cross l v I a)
    (hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c) :
    ∑ c ∈ G, ∑ i ∈ Finset.range (lenB l I a - 4 * b - 1), (((lenB l I a - 4 * b : ℕ) : ℝ) - 1 - i) / (lenB l I a - 4 * b : ℕ) *
        ‖meanM l v Y g ω a (sh a (lenA l I a + 2 * b + i + 1) c) - meanM l v Y g ω a (sh a (lenA l I a + 2 * b + i) c)‖ ^ 2 ≤
      ∑ x ∈ fullCell l v (nxtCell l I a), wtL b l v a x * gradAt b l v Y g ω a x := by
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  have hl := h.hl
  have hL := h.hL
  have hM := h.hM
  have hMl := h.hMl
  refine le_trans (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi => ?_)
    (sum_second_le (by omega) (by omega) hI (fun x => wtL b l v a x * gradAt b l v Y g ω a x)
      (fun x => mul_nonneg (weights b l v a x).2.1 (gradAt_nonneg b l v Y g ω a x)) hG (q := 2 * b)
      (m := lenB l I a - 4 * b - 1) (by omega))
  have hi := Finset.mem_range.1 hi
  obtain ⟨p1, p2⟩ := pos_second l (by omega) (by omega) v I a hI c (hG hc) (2 * b + i) (by omega)
  have hg := hGood c hc
  have e1 : sh a (lenA l I a + 2 * b + i) c = sh a (lenA l I a + (2 * b + i)) c := by rw [add_assoc]
  have e2 : lenA l I a + 2 * b + i + 1 = lenA l I a + (2 * b + i + 1) := by omega
  have e3 : lenA l (nxtCell l I a) a = lenB l I a := rfl
  refine le_of_eq ?_
  unfold wtL gradAt
  rw [e1, p1, p2, sh_add_ee, e2, ← add_assoc, e3, ite_eq_left ⟨by omega, by omega⟩,
    ite_eq_left ⟨hg.1 _ (by omega), by rw [add_assoc]; exact hg.1 _ (by omega), hg.2.2 _ (by omega) (by omega),
      by rw [add_assoc]; exact hg.2.2 _ (by omega) (by omega)⟩]
  have : 2 * b + i - 2 * b = i := by omega
  rw [this]

open Classical in
set_option maxHeartbeats 1600000 in
/-- **The potential at one wall.** -/
theorem wall_bound (h : Sizes δ κ b l M L) (hI : ValidCell l I) (hw : WeakWall κ l v Y ω I (nxtCell l I a)) :
    ∑ x, (if wallL l v a x = I then potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 else 0) ≤
      (1 + 4 * δ) * (∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v (nxtCell l I a), wtL b l v a x * gradAt b l v Y g ω a x) +
      500 / δ * (∑ s ∈ fullCell l v I, dens δ κ l M v Y g a ω s + ∑ s ∈ fullCell l v (nxtCell l I a), dens δ κ l M v Y g a ω s) := by
  have hl := h.hl
  have hL := h.hL
  have hb := h.hb
  have hM := h.hM
  have hMl := h.hMl
  have hδ := h.hδ
  have hδ1 := h.hδ1
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by omega) (by omega) I a hI
  obtain ⟨c1, c2, c3, c4⟩ := card_cross l (by omega) (by omega) v I a hI
  obtain ⟨w1, w2⟩ := card_wall l (by omega) (by omega) v I a hI
  have hbad := bad_lines κ b l (by omega) (by omega) hL v Y ω a I hI hw
  set I' := nxtCell l I a with hI'
  set S := cross l v I a with hS
  set G := S.filter fun c => GoodLine b l v Y ω a I c with hGdef
  have hG : G ⊆ S := Finset.filter_subset _ _
  have hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c := fun c hc => (Finset.mem_filter.1 hc).2
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hN : (l : ℝ) ^ 2 ≤ S.card := by exact_mod_cast c1
  have hN0 : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hN
  have hSG : (S.card : ℝ) = G.card + (S.filter fun c => ¬GoodLine b l v Y ω a I c).card := by
    rw [hGdef]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun c => GoodLine b l v Y ω a I c)).symm
  have hGc := good_count h hN hbad hSG
  have hbl0 : 0 ≤ 4 * (b : ℝ) / l := by positivity
  have hGc' : (1 - δ ^ 2) * (S.card : ℝ) ≤ G.card := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hN0.le) hGc
    linarith
  have hd2 : δ ^ 2 ≤ 1 / 16 := by
    calc δ ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      _ = 1 / 16 := by norm_num
  have hG0 : (0 : ℝ) < G.card := lt_of_lt_of_le (mul_pos (by linarith) hN0) hGc'
  have hGne : G.Nonempty := Finset.card_pos.1 (by exact_mod_cast hG0)
  obtain ⟨c₀, hc₀⟩ := hGne
  have hGne : G.Nonempty := ⟨c₀, hc₀⟩
  have p1 := fun c (hc : c ∈ G) i hi => pos_first l (by omega) (by omega) v I a hI c (hG hc) i hi
  have p2 := fun c (hc : c ∈ G) i hi => pos_second l (by omega) (by omega) v I a hI c (hG hc) i hi
  -- the two averages over the cells
  have t₁ := lineAvg_le (Y := Y) (ω := ω) (a := a) (g := g) h (G := G) (q := 2 * b) (m := lenA l I a - 4 * b) I
    (sh a 0 c₀) (p1 c₀ hc₀ 0 (by omega)).1 ⟨fun z hz => (hw.1 z hz).1, hw.2.1⟩
    (fun c hc c' hc' i hi i' hi' he => by
      have e1 := (p1 c hc (2 * b + i) (by omega)).2
      have e2 := (p1 c' hc' (2 * b + i') (by omega)).2
      rw [he] at e1
      have : i = i' := by omega
      subst this
      exact ⟨add_right_cancel he, rfl⟩)
    (fun c hc i hi => by
      obtain ⟨m, hm⟩ : ∃ m, 2 * b + i = m + 1 := ⟨2 * b + i - 1, by omega⟩
      refine ⟨(p1 c hc _ (by omega)).1, (hGood c hc).1 _ (by omega), ?_, ?_, ?_, ?_⟩
      · rw [sh_add_ee]; exact (p1 c hc _ (by omega)).1
      · rw [hm, sh_sub_ee]; exact (p1 c hc _ (by omega)).1
      · rw [sh_add_ee]; exact (hGood c hc).1 _ (by omega)
      · rw [hm, sh_sub_ee]; exact (hGood c hc).1 _ (by omega))
    (by rw [c3]; push_cast; exact good_sites h hN0.le b1 hGc)
  have t₂ := lineAvg_le (Y := Y) (ω := ω) (a := a) (g := g) h (G := G) (q := lenA l I a + 2 * b) (m := lenB l I a - 4 * b) I'
    (sh a (lenA l I a + 0) c₀) (p2 c₀ hc₀ 0 (by omega)).1 ⟨fun z hz => (hw.1 z hz).2, hw.2.2.1⟩
    (fun c hc c' hc' i hi i' hi' he => by
      have e1 := (p2 c hc (2 * b + i) (by omega)).2
      have e2 := (p2 c' hc' (2 * b + i') (by omega)).2
      rw [add_assoc, add_assoc] at he
      rw [he] at e1
      have : i = i' := by omega
      subst this
      exact ⟨add_right_cancel he, rfl⟩)
    (fun c hc i hi => by
      obtain ⟨m, hm⟩ : ∃ m, 2 * b + i = m + 1 := ⟨2 * b + i - 1, by omega⟩
      have hm' : lenA l I a + 2 * b + i = lenA l I a + m + 1 := by omega
      have e0 : lenA l I a + 2 * b + i = lenA l I a + (2 * b + i) := by omega
      refine ⟨by rw [e0]; exact (p2 c hc _ (by omega)).1, (hGood c hc).1 _ (by omega), ?_, ?_, ?_, ?_⟩
      · rw [sh_add_ee, e0, add_assoc]; exact (p2 c hc _ (by omega)).1
      · rw [hm', sh_sub_ee]; exact (p2 c hc _ (by omega)).1
      · rw [sh_add_ee]; exact (hGood c hc).1 _ (by omega)
      · rw [hm', sh_sub_ee]; exact (hGood c hc).1 _ (by omega))
    (by rw [c4]; push_cast; exact good_sites h hN0.le b3 hGc)
  -- the main term
  set A : ℝ := (‖lineAvg l v Y g a ω G (lenA l I a - 2 * b - (M - 4 * b)) (M - 4 * b) -
            lineAvg l v Y g a ω G (2 * b) (lenA l I a - 4 * b)‖ +
          ‖lineAvg l v Y g a ω G (lenA l I a + 2 * b) (M - 4 * b) -
            lineAvg l v Y g a ω G (lenA l I a + 2 * b) (lenB l I a - 4 * b)‖) ^ 2 with hA
  have hgap : gapLen l I a = lenA l I a - lenA l I a / 2 + lenB l I a / 2 := rfl
  have hmain : A ≤ (gapLen l I a : ℝ) / G.card * (∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v I', wtL b l v a x * gradAt b l v Y g ω a x) := by
    have h2 := two_sides G hGne (fun c i => meanM l v Y g ω a (sh a i c)) (2 * b) (lenA l I a - 4 * b) (lenA l I a + 2 * b)
      (lenB l I a - 4 * b) (M - 4 * b) (gapLen l I a) (by omega) (by omega) (by omega) (by rw [hgap]; omega)
    have e : 2 * b + (lenA l I a - 4 * b - (M - 4 * b)) = lenA l I a - 2 * b - (M - 4 * b) := by omega
    rw [e] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.sum_add_distrib]
    exact add_le_add (grad_first h hI hG hGood) (grad_second h hI hG hGood)
  -- the sum over the sites between the planes
  set R := Finset.univ.filter fun x => wallL l v a x = I with hR
  have hℓ : (l : ℝ) ≤ gapLen l I a := by
    have : l ≤ gapLen l I a := by rw [hgap]; omega
    exact_mod_cast this
  have hℓ0 : (0 : ℝ) < gapLen l I a := by linarith
  have hkr : (M : ℝ) / 2 ≤ (M - 4 * b : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    have : (8 * (b : ℝ)) ≤ M := by exact_mod_cast hM
    push_cast
    linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hk0 : (0 : ℝ) < (M - 4 * b : ℕ) := by linarith
  have hang0 : 0 ≤ cellAngle ω I I' := angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _)
  have hrest0 : 0 ≤ restSum κ l M v Y g a ω I :=
    add_nonneg (Finset.sum_nonneg fun s _ => add_nonneg (add_nonneg (singAt_nonneg s) (dipAt_nonneg s)) (crossAt_nonneg s))
      (Finset.sum_nonneg fun s _ => dipAt_nonneg s)
  set τ₁ := ‖lineAvg l v Y g a ω G (2 * b) (lenA l I a - 4 * b)‖ ^ 2 with hτ₁
  set τ₂ := ‖lineAvg l v Y g a ω G (lenA l I a + 2 * b) (lenB l I a - 4 * b)‖ ^ 2 with hτ₂
  have hpoint : ∀ x ∈ R, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 ≤ 1 / (gapLen l I a : ℝ) ^ 2 *
      ((1 + δ) * A + 6 / δ * (τ₁ + τ₂ + 1 / ((G.card : ℝ) * (M - 4 * b : ℕ)) * (5 * restSum κ l M v Y g a ω I)) +
        6 / δ * (1 / ((G.card : ℝ) * (M - 4 * b : ℕ)) * (5 * (κ ^ 2 * pairAt l v Y g ω x)))) := by
    intro x hx
    have hxI : wallL l v a x = I := (Finset.mem_filter.1 hx).2
    have hpot : potV κ l v Y ω a x = cellAngle ω I I' / (gapLen l I a : ℝ) ^ 2 := by
      unfold potV
      rw [hxI, ite_eq_left hw]
    have hp0 := pairAt_nonneg (l := l) (v := v) (Y := Y) (g := g) (ω := ω) x
    have hA0 : 0 ≤ A := sq_nonneg _
    have e : potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 =
        1 / (gapLen l I a : ℝ) ^ 2 * (cellAngle ω I I' * ‖amplAt l v Y g ω x‖ ^ 2) := by rw [hpot]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hxf : Flipped l v ω x
    · rw [amplAt_flipped l v Y g ω x hxf]
      have : 0 ≤ τ₁ := sq_nonneg _
      have : 0 ≤ τ₂ := sq_nonneg _
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · refine (wall_point h hI hw hG hGood hGne x (w1 x hxI) hxf).trans (le_of_eq ?_)
      ring
  have hsumR : ∑ x, (if wallL l v a x = I then potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 else 0) =
      ∑ x ∈ R, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 := by rw [hR, Finset.sum_filter]
  have hRpair : ∑ x ∈ R, pairAt l v Y g ω x ≤ ∑ x ∈ fullCell l v I, pairAt l v Y g ω x +
      ∑ x ∈ fullCell l v I', pairAt l v Y g ω x := by
    have hdis : Disjoint (fullCell l v I) (fullCell l v I') := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_fullCell] at hx hx'
      exact nxt_ne l (by omega) (by omega) I a hI (hx'.symm.trans hx)
    rw [← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => pairAt_nonneg x
    rw [Finset.mem_union, mem_fullCell, mem_fullCell]
    exact w1 x (Finset.mem_filter.1 hx).2
  rw [hsumR]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, w2, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  -- the numbers
  have hsn : ∀ (f : T3 L → ℝ) (J : T3 L), (∀ x, 0 ≤ f x) → 0 ≤ ∑ x ∈ fullCell l v J, f x := fun f J hf =>
    Finset.sum_nonneg fun x _ => hf x
  have hcard1 : ((fullCell l v I).card : ℝ) = lenA l I a * S.card := by rw [c3]; push_cast; rfl
  have hcard2 : ((fullCell l v I').card : ℝ) = lenB l I a * S.card := by rw [c4]; push_cast; rfl
  have hb1r : (l : ℝ) ≤ lenA l I a := by exact_mod_cast b1
  have hb3r : (l : ℝ) ≤ lenB l I a := by exact_mod_cast b3
  have har := wall_arith (δ := δ) (κ := κ) (N := S.card) (Gc := G.card) (k := (M - 4 * b : ℕ)) (ℓ := gapLen l I a) (l := l) (M := M)
    (n₁ := (fullCell l v I).card) (n₂ := (fullCell l v I').card) (c₁ := (G.card : ℝ) * (lenA l I a - 4 * b : ℕ))
    (c₂ := (G.card : ℝ) * (lenB l I a - 4 * b : ℕ))
    (Gr := ∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v I', wtL b l v a x * gradAt b l v Y g ω a x) (t₁ := τ₁) (t₂ := τ₂)
    (P := ∑ x ∈ fullCell l v I, pairAt l v Y g ω x + ∑ x ∈ fullCell l v I', pairAt l v Y g ω x)
    (Sg₁ := ∑ x ∈ fullCell l v I, singAt κ l M v Y g a ω x) (Sg₂ := ∑ x ∈ fullCell l v I', singAt κ l M v Y g a ω x)
    (Dp₁ := ∑ x ∈ fullCell l v I, dipAt l v Y g a ω x) (Dp₂ := ∑ x ∈ fullCell l v I', dipAt l v Y g a ω x)
    (Cr₁ := ∑ x ∈ fullCell l v I, crossAt κ l M v Y g a ω x) (Cr₂ := ∑ x ∈ fullCell l v I', crossAt κ l M v Y g a ω x)
    (Mn₁ := ∑ x ∈ fullCell l v I, meanAt κ l v Y g a ω x) (Mn₂ := ∑ x ∈ fullCell l v I', meanAt κ l v Y g a ω x)
    (Sf₁ := ∑ x ∈ fullCell l v I, selfAt l v Y g a ω x) (Sf₂ := ∑ x ∈ fullCell l v I', selfAt l v Y g a ω x)
    (Wt₁ := ∑ x ∈ fullCell l v I, weightAt κ l v Y g ω x) (Wt₂ := ∑ x ∈ fullCell l v I', weightAt κ l v Y g ω x)
    hδ hδ1 (by linarith) hM0 (by exact_mod_cast (by omega : M ≤ l)) hN hGc' hℓ hkr
    (by rw [hcard1]; gcongr) (by rw [hcard2]; gcongr)
    (by rw [hcard1]; exact good_sites h hN0.le b1 hGc) (by rw [hcard2]; exact good_sites h hN0.le b3 hGc)
    (add_nonneg (hsn _ _ fun x => mul_nonneg (weights b l v a x).1 (gradAt_nonneg b l v Y g ω a x))
      (hsn _ _ fun x => mul_nonneg (weights b l v a x).2.1 (gradAt_nonneg b l v Y g ω a x)))
    (add_nonneg (hsn _ _ pairAt_nonneg) (hsn _ _ pairAt_nonneg)) (hsn _ _ singAt_nonneg) (hsn _ _ singAt_nonneg)
    (hsn _ _ dipAt_nonneg) (hsn _ _ dipAt_nonneg) (hsn _ _ crossAt_nonneg) (hsn _ _ crossAt_nonneg)
    (hsn _ _ meanAt_nonneg) (hsn _ _ meanAt_nonneg) (hsn _ _ selfAt_nonneg) (hsn _ _ selfAt_nonneg)
    (hsn _ _ weightAt_nonneg) (hsn _ _ weightAt_nonneg) t₁ t₂
  refine le_trans ?_ (har.trans (le_of_eq ?_))
  · have hrs : restSum κ l M v Y g a ω I = ∑ x ∈ fullCell l v I, singAt κ l M v Y g a ω x +
        ∑ x ∈ fullCell l v I, dipAt l v Y g a ω x + ∑ x ∈ fullCell l v I, crossAt κ l M v Y g a ω x +
          ∑ x ∈ fullCell l v I', dipAt l v Y g a ω x := by
      unfold restSum
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← hrs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    refine add_le_add ?_ ?_
    · gcongr
    · gcongr
  · congr 2
    unfold dens
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end WeakExchange.Flex
