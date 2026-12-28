-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.Outside for cut cells of rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexSize
public import WeakExchange.Outside
import all WeakExchange.Outside
import Mathlib

/-! # Cut cells and lattice boxes for rectangular meshes -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable [Mesh] {d : Dim} {L q l : ℕ} [NeZero L]

open Classical in
private lemma cutZone_subset_slices (D : Grid d L q) (hl : 1 ≤ l) (h2lq : 2 * l ≤ q)
    (hqL : q ≤ L) (_h4lL : 4 * l + 1 < L) {u : Sites d L → Kind}
    (I : Region d L) (S₁ S_surf : Finset (Sites d L))
    (hS₁ : S₁ ⊆ nonVoidCubes d L q u)
    (hcov : Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q))
    (hrim : ∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf)
    (v : Sites d L) :
    ((Iᶜ ∩ nonVoidZone d L q u).filter fun z : Sites d L =>
      ¬(fullCell l v (cellIdx l v z) ⊆ Iᶜ ∩ nonVoidZone d L q u)) ⊆
      cutZoneSurfSlice d L q l I S_surf ∪ cutZoneNvSlice d L q l S₁ := by
  let E := Iᶜ
  let Y_zone := nonVoidZone d L q u
  have hlL : l ≤ L := by omega
  have h1L : 1 < L := by omega
  have hone_ne_zero : (1 : ZMod L) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt h1L] at hv
    omega
  intro z hz
  obtain ⟨hz_EY, hnot_sub⟩ := Finset.mem_filter.mp hz
  obtain ⟨w, hw_cell, hw_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨u_off, hu_off, hw_eq⟩ :=
    near_of_same_cell l hl hlL v z w (Finset.mem_filter.mp hw_cell).2.symm
  obtain ⟨j₀, v₁, v₂, hv₁, hv₂, hq₁_EY, hq₂_not, hstep⟩ :=
    exists_manhattan_boundary_step (E ∩ Y_zone) z hz_EY (2 * l) _ u_off rfl
      (by simpa [Nat.cast_mul] using hu_off) (hw_eq ▸ hw_not)
  let q₁ : Sites d L := z + fun j => (v₁ j : ZMod L)
  let q₂ : Sites d L := z + fun j => (v₂ j : ZMod L)
  change q₁ ∈ E ∩ Y_zone at hq₁_EY
  change q₂ ∉ E ∩ Y_zone at hq₂_not
  by_cases hq₂_E : q₂ ∈ E
  · refine Finset.mem_union_right _ ?_
    unfold cutZoneNvSlice
    have hq₂_nY : q₂ ∉ Y_zone := fun hY => hq₂_not (Finset.mem_inter.mpr ⟨hq₂_E, hY⟩)
    obtain ⟨c, hc_S₁, hq₁_enl⟩ := Finset.mem_biUnion.mp (hcov hq₁_EY)
    have hc_nv : c ∈ nonVoidCubes d L q u := hS₁ hc_S₁
    have henl_eq : enlarged d L q c = (enlargedCorners d L q 1 c).biUnion (cube q) := by
      simp [enlarged, enlargedCorners]
    rw [henl_eq] at hq₁_enl
    obtain ⟨b', hb'_ec, hq₁_b'⟩ := Finset.mem_biUnion.mp hq₁_enl
    have hb'_cor : b' ∈ corners d L q := (Finset.mem_filter.mp hb'_ec).1
    let b_Y := siteCorner q q₁
    have hb_eq : b_Y = b' := siteCorner_unique_of_mem_cube D.positive D.divides hb'_cor hq₁_b'
    have hb_ec : b_Y ∈ enlargedCorners d L q 1 c := hb_eq ▸ hb'_ec
    have hb_cor : b_Y ∈ corners d L q := hb_eq ▸ hb'_cor
    have hq₁_cube : q₁ ∈ cube q b_Y := hb_eq ▸ hq₁_b'
    have hcube_sub_Y : cube q b_Y ⊆ Y_zone := by
      intro y hy
      refine Finset.mem_biUnion.mpr ⟨c, hc_nv, ?_⟩
      rw [henl_eq]
      exact Finset.mem_biUnion.mpr ⟨b_Y, hb_ec, hy⟩
    have hq₂_ncube : q₂ ∉ cube q b_Y := fun h => hq₂_nY (hcube_sub_Y h)
    have hπ_mem : q₁ j₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)) := by
      rcases hstep with hpos | hneg
      · have hq₂_step : q₂ = q₁ + (Pi.single j₀ 1 : Sites d L) := by
          funext j; dsimp only [q₁, q₂]
          by_cases hj : j = j₀
          · subst hj; simp [hpos]; ring
          · simp [hpos, hj]
        have hc1 := (cube_out_coord D.positive hqL hq₁_cube j₀).1 (hq₂_step ▸ hq₂_ncube)
        simp [hc1]
      · have hq₂_step : q₂ = q₁ - (Pi.single j₀ 1 : Sites d L) := by
          funext j; dsimp only [q₁, q₂]
          by_cases hj : j = j₀
          · subst hj; simp [hneg]; ring
          · simp [hneg, hj]
        have hc2 := (cube_out_coord D.positive hqL hq₁_cube j₀).2 (hq₂_step ▸ hq₂_ncube)
        simp [hc2]
    have hz_enl : z ∈ (enlargedCorners d L q 1 b_Y).biUnion (cube q) := by
      have h1 : z ∈ enlarged d L q b_Y :=
        mem_enlarged_of_offset hb_cor D.positive D.divides hqL hq₁_cube (-v₁)
          (fun j => by
            rw [Pi.neg_apply, abs_neg]
            exact (hv₁ j).trans (by exact_mod_cast h2lq))
          (by funext j; dsimp only [q₁]; simp)
      simpa [enlarged, enlargedCorners] using h1
    obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
    refine Finset.mem_biUnion.mpr ⟨c, hc_S₁,
      Finset.mem_biUnion.mpr ⟨b_Y, hb_ec,
        Finset.mem_biUnion.mpr ⟨a, ha_ec,
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
            Finset.mem_filter.mpr ⟨hz_a, q₁ j₀, hπ_mem, -v₁ j₀, ?_, ?_⟩⟩⟩⟩⟩
    · rw [abs_neg]; simpa [Nat.cast_mul] using hv₁ j₀
    · dsimp only [q₁]; simp
  · refine Finset.mem_union_left _ ?_
    unfold cutZoneSurfSlice
    have hq₁_E : q₁ ∈ Iᶜ := (Finset.mem_inter.mp hq₁_EY).1
    have hq₂_I : q₂ ∈ I := by simpa [E] using hq₂_E
    have hadj_step : ∀ p : Sites d L, (torusGraph d.toNat L).Adj p (p + (Pi.single j₀ 1 : Sites d L)) := by
      intro p
      refine ⟨fun he => ?_, j₀, Or.inl rfl⟩
      have hj := congrFun he j₀
      simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hj
      exact hone_ne_zero hj
    rcases hstep with hpos | hneg
    · have hq₂_step : q₂ = q₁ + (Pi.single j₀ 1 : Sites d L) := by
        funext j; dsimp only [q₁, q₂]
        by_cases hj : j = j₀
        · subst hj; simp [hpos]; ring
        · simp [hpos, hj]
      have hbd : (q₁, q₂) ∈ boundary d L Iᶜ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁_E, by simpa using hq₂_I⟩,
          hq₂_step ▸ hadj_step q₁⟩
      have hc_p : siteCorner q q₁ ∈ S_surf :=
        hrim q₁ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q₁, q₂), hbd, rfl⟩))
      have hcp_cor : siteCorner q q₁ ∈ corners d L q := siteCorner_mem_corners D.positive q₁
      have hq₁_cube : q₁ ∈ cube q (siteCorner q q₁) := mem_cube_siteCorner D.positive q₁
      have hpl : q₁ j₀ ∈ planes d I (cube q (siteCorner q q₁)) j₀ := by
        refine Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hq₁_cube, ?_⟩, rfl⟩
        have hq₁_nI : q₁ ∉ I := Finset.mem_compl.mp hq₁_E
        rw [← hq₂_step]; tauto
      have hz_enl : z ∈ (enlargedCorners d L q 1 (siteCorner q q₁)).biUnion (cube q) := by
        have h1 : z ∈ enlarged d L q (siteCorner q q₁) :=
          mem_enlarged_of_offset hcp_cor D.positive D.divides hqL hq₁_cube (-v₁)
            (fun j => by
              rw [Pi.neg_apply, abs_neg]
              exact (hv₁ j).trans (by exact_mod_cast h2lq))
            (by funext j; dsimp only [q₁]; simp)
        simpa [enlarged, enlargedCorners] using h1
      obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
      refine Finset.mem_biUnion.mpr ⟨siteCorner q q₁, hc_p,
        Finset.mem_biUnion.mpr ⟨a, ha_ec,
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
            Finset.mem_filter.mpr ⟨hz_a, q₁ j₀, hpl, -v₁ j₀, ?_, ?_⟩⟩⟩⟩
      · rw [abs_neg]; simpa [Nat.cast_mul] using hv₁ j₀
      · dsimp only [q₁]; simp
    · have hq₁_step : q₁ = q₂ + (Pi.single j₀ 1 : Sites d L) := by
        funext j; dsimp only [q₁, q₂]
        by_cases hj : j = j₀
        · subst hj; simp [hneg]; ring
        · simp [hneg, hj]
      have hbd : (q₂, q₁) ∈ boundary d L I :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₂_I, hq₁_E⟩,
          hq₁_step ▸ hadj_step q₂⟩
      have hc_p : siteCorner q q₂ ∈ S_surf :=
        hrim q₂ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q₂, q₁), hbd, rfl⟩))
      have hcp_cor : siteCorner q q₂ ∈ corners d L q := siteCorner_mem_corners D.positive q₂
      have hq₂_cube : q₂ ∈ cube q (siteCorner q q₂) := mem_cube_siteCorner D.positive q₂
      have hpl : q₂ j₀ ∈ planes d I (cube q (siteCorner q q₂)) j₀ := by
        refine Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hq₂_cube, ?_⟩, rfl⟩
        have hq₁_nI : q₁ ∉ I := Finset.mem_compl.mp hq₁_E
        rw [← hq₁_step]; tauto
      have hz_enl : z ∈ (enlargedCorners d L q 1 (siteCorner q q₂)).biUnion (cube q) := by
        have h1 : z ∈ enlarged d L q (siteCorner q q₂) :=
          mem_enlarged_of_offset hcp_cor D.positive D.divides hqL hq₂_cube (-v₂)
            (fun j => by
              rw [Pi.neg_apply, abs_neg]
              exact (hv₂ j).trans (by exact_mod_cast h2lq))
            (by funext j; dsimp only [q₂]; simp)
        simpa [enlarged, enlargedCorners] using h1
      obtain ⟨a, ha_ec, hz_a⟩ := Finset.mem_biUnion.mp hz_enl
      refine Finset.mem_biUnion.mpr ⟨siteCorner q q₂, hc_p,
        Finset.mem_biUnion.mpr ⟨a, ha_ec,
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
            Finset.mem_filter.mpr ⟨hz_a, q₂ j₀, hpl, -v₂ j₀, ?_, ?_⟩⟩⟩⟩
      · rw [abs_neg]; simpa [Nat.cast_mul] using hv₂ j₀
      · dsimp only [q₂]; simp

open Classical in
lemma cutZone_card_le (D : Grid d L q) (hl : 1 ≤ l) (h2lq : 2 * l ≤ q)
    (hqL : q ≤ L) (h4lL : 4 * l + 1 < L)
    {A : ℝ} (hA : 0 ≤ A) {u : Sites d L → Kind}
    (I : Region d L) (S₁ S_surf : Finset (Sites d L))
    (hS₁ : S₁ ⊆ nonVoidCubes d L q u)
    (hcov : Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q))
    (hS_surf : S_surf ⊆ corners d L q)
    (hrim : ∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (v : Sites d L) :
    (((Iᶜ ∩ nonVoidZone d L q u).filter fun z : Sites d L =>
        ¬(fullCell l v (cellIdx l v z) ⊆ Iᶜ ∩ nonVoidZone d L q u)).card : ℝ) ≤
      (3 ^ d.toNat * 3 ^ d.toNat * (d.toNat : ℝ) * 10) *
        (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) +
      (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
        A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
  have hsub := cutZone_subset_slices D hl h2lq hqL h4lL I S₁ S_surf hS₁ hcov hrim v
  have h5l : ((2 * (2 * l) + 1 : ℕ) : ℝ) ≤ 5 * (l : ℝ) := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast; linarith
  have hZ_surf_le :
      ((cutZoneSurfSlice d L q l I S_surf).card : ℝ) ≤
        (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
          A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
    have hnat : (cutZoneSurfSlice d L q l I S_surf).card ≤
        ∑ c_p ∈ S_surf, 3 ^ d.toNat *
          ∑ j₀ : Fin d.toNat,
            (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) := by
      unfold cutZoneSurfSlice
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c_p hc_p => ?_)
      refine Finset.card_biUnion_le.trans ?_
      have hec : (enlargedCorners d L q 1 c_p).card ≤ 3 ^ d.toNat := by
        simpa using enlargedCorners_card_le D.positive D.divides 1 (hS_surf hc_p)
      calc
        ∑ a ∈ enlargedCorners d L q 1 c_p,
            (Finset.univ.biUnion fun j₀ : Fin d.toNat =>
              (cube q a).filter fun z : Sites d L =>
                ∃ π₀ ∈ planes d I (cube q c_p) j₀,
                  ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
          ≤ ∑ _a ∈ enlargedCorners d L q 1 c_p,
              ∑ j₀ : Fin d.toNat,
                (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) :=
            Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun j₀ _ =>
                thick_plane_slice_card_le q (2 * l) a j₀ (planes d I (cube q c_p) j₀))
        _ = (enlargedCorners d L q 1 c_p).card *
              ∑ j₀ : Fin d.toNat,
                (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 ^ d.toNat *
              ∑ j₀ : Fin d.toNat,
                (planes d I (cube q c_p) j₀).card * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) :=
            Nat.mul_le_mul_right _ hec
    calc
      ((cutZoneSurfSlice d L q l I S_surf).card : ℝ)
        ≤ ∑ c_p ∈ S_surf, (3 : ℝ) ^ d.toNat *
            ∑ j₀ : Fin d.toNat,
              ((planes d I (cube q c_p) j₀).card : ℝ) *
                ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
          exact_mod_cast hnat
      _ ≤ ∑ _c_p ∈ S_surf, (3 : ℝ) ^ d.toNat *
            ∑ _j₀ : Fin d.toNat, A * (5 * (l : ℝ)) * (q : ℝ) ^ (d.toNat - 1) := by
          refine Finset.sum_le_sum fun c_p hc_p =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₀ _ => ?_)
              (pow_nonneg (by norm_num) _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hplanes c_p hc_p j₀) h5l (Nat.cast_nonneg _) hA)
            (pow_nonneg (Nat.cast_nonneg q) _)
      _ = (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hZ_nv_le :
      ((cutZoneNvSlice d L q l S₁).card : ℝ) ≤
        (3 ^ d.toNat * 3 ^ d.toNat * (d.toNat : ℝ) * 10) *
          (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) := by
    have hnat : (cutZoneNvSlice d L q l S₁).card ≤
        S₁.card * (3 ^ d.toNat * (3 ^ d.toNat *
          (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))))) := by
      unfold cutZoneNvSlice
      calc
        (cutZoneNvSlice d L q l S₁).card ≤ ∑ c ∈ S₁,
            ((enlargedCorners d L q 1 c).biUnion fun b_Y =>
              (enlargedCorners d L q 1 b_Y).biUnion fun a =>
                Finset.univ.biUnion fun j₀ : Fin d.toNat =>
                  (cube q a).filter fun z : Sites d L =>
                    ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                      ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ S₁, 3 ^ d.toNat * (3 ^ d.toNat *
              (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)))) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_cor : c ∈ corners d L q := (Finset.mem_filter.mp (hS₁ hc)).1
          have hec_c : (enlargedCorners d L q 1 c).card ≤ 3 ^ d.toNat := by
            simpa using enlargedCorners_card_le D.positive D.divides 1 hc_cor
          refine Finset.card_biUnion_le.trans ?_
          calc
            ∑ b_Y ∈ enlargedCorners d L q 1 c,
                ((enlargedCorners d L q 1 b_Y).biUnion fun a =>
                  Finset.univ.biUnion fun j₀ : Fin d.toNat =>
                    (cube q a).filter fun z : Sites d L =>
                      ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                        ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
              ≤ ∑ _b_Y ∈ enlargedCorners d L q 1 c,
                  3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))) := by
                refine Finset.sum_le_sum fun b_Y hb_Y => ?_
                have hb_cor : b_Y ∈ corners d L q := (Finset.mem_filter.mp hb_Y).1
                have hec_b : (enlargedCorners d L q 1 b_Y).card ≤ 3 ^ d.toNat := by
                  simpa using enlargedCorners_card_le D.positive D.divides 1 hb_cor
                refine Finset.card_biUnion_le.trans ?_
                calc
                  ∑ a ∈ enlargedCorners d L q 1 b_Y,
                      (Finset.univ.biUnion fun j₀ : Fin d.toNat =>
                        (cube q a).filter fun z : Sites d L =>
                          ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                            ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
                    ≤ ∑ _a ∈ enlargedCorners d L q 1 b_Y,
                        d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)) := by
                      refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans ?_
                      calc
                        ∑ j₀ : Fin d.toNat,
                            ((cube q a).filter fun z : Sites d L =>
                              ∃ π₀ ∈ ({b_Y j₀, b_Y j₀ + ((q - 1 : ℕ) : ZMod L)} : Finset (ZMod L)),
                                ∃ m : ℤ, |m| ≤ ((2 * l : ℕ) : ℤ) ∧ z j₀ = π₀ + (m : ZMod L)).card
                          ≤ ∑ _j₀ : Fin d.toNat,
                              2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1) := by
                            refine Finset.sum_le_sum fun j₀ _ => ?_
                            refine (thick_plane_slice_card_le q (2 * l) a j₀ _).trans ?_
                            exact Nat.mul_le_mul_right _
                              (Nat.mul_le_mul_right _ (Finset.card_insert_le _ _))
                        _ = d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)) := by
                            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                  _ = (enlargedCorners d L q 1 b_Y).card *
                        (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))) := by
                      rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ 3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))) :=
                      Nat.mul_le_mul_right _ hec_b
            _ = (enlargedCorners d L q 1 c).card *
                  (3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)))) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 3 ^ d.toNat *
                  (3 ^ d.toNat * (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1)))) :=
                Nat.mul_le_mul_right _ hec_c
        _ = S₁.card * (3 ^ d.toNat * (3 ^ d.toNat *
              (d.toNat * (2 * (2 * (2 * l) + 1) * q ^ (d.toNat - 1))))) := by
          rw [Finset.sum_const, smul_eq_mul]
    have hreal : ((cutZoneNvSlice d L q l S₁).card : ℝ) ≤
        (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat *
          ((d.toNat : ℝ) * (2 * ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1))))) := by
      exact_mod_cast hnat
    have hZ_nv_step :
        (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat *
          ((d.toNat : ℝ) * (2 * ((2 * (2 * l) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d.toNat - 1))))) ≤
        (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * ((3 : ℝ) ^ d.toNat *
          ((d.toNat : ℝ) * (2 * (5 * (l : ℝ)) * (q : ℝ) ^ (d.toNat - 1))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h5l zero_le_two)
                (pow_nonneg (Nat.cast_nonneg q) _))
              (Nat.cast_nonneg _))
            (pow_nonneg (by norm_num) _))
          (pow_nonneg (by norm_num) _))
        (Nat.cast_nonneg _)
    exact (hreal.trans hZ_nv_step).trans (le_of_eq (by ring))
  have hcard_u :
      (((Iᶜ ∩ nonVoidZone d L q u).filter fun z : Sites d L =>
          ¬(fullCell l v (cellIdx l v z) ⊆ Iᶜ ∩ nonVoidZone d L q u)).card : ℝ) ≤
        ((cutZoneSurfSlice d L q l I S_surf).card : ℝ) +
          ((cutZoneNvSlice d L q l S₁).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  linarith only [hcard_u, hZ_surf_le, hZ_nv_le]

lemma fullCell_subset_latBox (hl : 1 ≤ l) (hlL : l ≤ L) (v : Sites d L) {i : Sites d L}
    (hne : (fullCell l v i).Nonempty) :
    ∃ c : Fin d.toNat → ℤ,
      fullCell l v i ⊆ (latBox c (fun _ => 4 * l + 1)).image (BallTrial.toTorus L) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_idx : cellIdx l v x₀ = i := (Finset.mem_filter.mp hx₀).2
  let c : Fin d.toNat → ℤ := fun j => ((x₀ j).val : ℤ) - 2 * (l : ℤ)
  refine ⟨c, fun y hy => ?_⟩
  have hsame : cellIdx l v x₀ = cellIdx l v y := hx₀_idx.trans (Finset.mem_filter.mp hy).2.symm
  obtain ⟨u_off, hu_off, hy_eq⟩ := near_of_same_cell l hl hlL v x₀ y hsame
  let z_Z : Fin d.toNat → ℤ := fun j => ((x₀ j).val : ℤ) + u_off j
  refine Finset.mem_image.mpr ⟨z_Z, ?_, ?_⟩
  · rw [ExDensity.mem_latBox]
    intro j
    have huj := abs_le.mp (hu_off j)
    dsimp only [c, z_Z]
    omega
  · funext j
    simp only [BallTrial.toTorus, z_Z]
    rw [hy_eq, Pi.add_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]

end WeakExchange.Flex
