-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.Outside for whole and cut cells of translated rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexExchangeCell
public import WeakExchange.FlexWall
public import WeakExchange.Outside
import Mathlib

/-! # Exterior exchange at a fixed mesh translation -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable [Mesh] {d : Dim} {L l : ℕ} [NeZero L] {τ₀ : ℝ}

/-- Split the bonds into those outside the mask, crossing its boundary, on a
cell wall, inside a cut cell, or inside a whole cell. -/
private lemma exchange_bond_decomposition (l : ℕ) (E Y_zone U₁ : Region d L)
    (hcov : E ∩ Y_zone ⊆ U₁) (hU₁_sub_Y : U₁ ⊆ Y_zone)
    (v : Sites d L) (f : Wave d L) :
    let cutZone := (E ∩ Y_zone).filter fun z => ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)
    let goodCells := Finset.univ.filter fun i : Sites d L =>
      (fullCell l v i).Nonempty ∧ fullCell l v i ⊆ E ∩ Y_zone
    singlets d E f ≤
      singlets d (E \ Y_zone) f +
        (2 * ((boundary d L U₁).card : ℝ) +
          (1 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
          d.toReal * (cutZone.card : ℝ)) * nsq f +
        ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
  intro cutZone goodCells
  -- Partition `bonds d L E`
  let B_sdiff := bonds d L (E \ Y_zone)
  let B_cross := (bonds d L E).filter fun e =>
    (e.1 ∈ E \ Y_zone ∧ e.2 ∈ E ∩ Y_zone) ∨ (e.1 ∈ E ∩ Y_zone ∧ e.2 ∈ E \ Y_zone)
  let B_wall := (bonds d L E).filter fun e =>
    e.1 ∈ E ∩ Y_zone ∧ e.2 ∈ E ∩ Y_zone ∧ cellIdx l v e.1 ≠ cellIdx l v e.2
  let B_cut := (bonds d L E).filter fun e =>
    e.1 ∈ cutZone ∧ e.2 ∈ E ∩ Y_zone ∧ cellIdx l v e.1 = cellIdx l v e.2
  have hbonds_cover :
      bonds d L E ⊆ B_sdiff ∪ B_cross ∪ B_wall ∪ B_cut ∪
        goodCells.biUnion (fun i => bonds d L (fullCell l v i)) := by
    intro e he
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨hxE, hyE⟩ := Finset.mem_product.mp hprod
    by_cases hxY : e.1 ∈ Y_zone <;> by_cases hyY : e.2 ∈ Y_zone
    · have hxEY : e.1 ∈ E ∩ Y_zone := Finset.mem_inter.mpr ⟨hxE, hxY⟩
      have hyEY : e.2 ∈ E ∩ Y_zone := Finset.mem_inter.mpr ⟨hyE, hyY⟩
      by_cases hcell : cellIdx l v e.1 = cellIdx l v e.2
      · by_cases hgood : fullCell l v (cellIdx l v e.1) ⊆ E ∩ Y_zone
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cellIdx l v e.1, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, hgood⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcell.symm⟩⟩, hadj⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨hxEY, hgood⟩, hyEY, hcell⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, hxEY, hyEY, hcell⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
          Or.inr ⟨Finset.mem_inter.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
          Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_inter.mpr ⟨hyE, hyY⟩⟩⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩, hadj⟩))))
  have hCross_card : B_cross.card ≤ 2 * (boundary d L U₁).card := by
    have hsub_cr : B_cross ⊆ boundary d L U₁ ∪ (boundary d L U₁).image Prod.swap := by
      intro e he
      obtain ⟨heB, hcases⟩ := Finset.mem_filter.mp he
      have hadj := (Finset.mem_filter.mp heB).2
      rcases hcases with ⟨hx_sd, hy_EY⟩ | ⟨hx_EY, hy_sd⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.2, e.1), ?_, by cases e; rfl⟩)
        have hy_U₁ : e.2 ∈ U₁ := hcov hy_EY
        have hx_nU₁ : e.1 ∉ U₁ := fun h => (Finset.mem_sdiff.mp hx_sd).2 (hU₁_sub_Y h)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy_U₁, Finset.mem_compl.mpr hx_nU₁⟩, hadj.symm⟩
      · refine Finset.mem_union_left _ ?_
        have hx_U₁ : e.1 ∈ U₁ := hcov hx_EY
        have hy_nU₁ : e.2 ∉ U₁ := fun h => (Finset.mem_sdiff.mp hy_sd).2 (hU₁_sub_Y h)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx_U₁, Finset.mem_compl.mpr hy_nU₁⟩, hadj⟩
    calc
      B_cross.card ≤ (boundary d L U₁).card + ((boundary d L U₁).image Prod.swap).card :=
        (Finset.card_le_card hsub_cr).trans (Finset.card_union_le _ _)
      _ ≤ (boundary d L U₁).card + (boundary d L U₁).card :=
        Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (boundary d L U₁).card := (two_mul _).symm
  have hWall_card : B_wall.card ≤ (wallBondsFrom d L l v (E ∩ Y_zone)).card := by
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨heB, hxEY, _, hne⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxEY, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp heB).2, hne⟩
  have hCut_card : (B_cut.card : ℝ) ≤ 2 * d.toReal * (cutZone.card : ℝ) := by
    have hsub_cut : B_cut ⊆ (cutZone ×ˢ Finset.univ).filter
        fun e => (torusGraph d.toNat L).Adj e.1 e.2 := by
      intro e he
      obtain ⟨heB, hxc, _, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxc, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp heB).2⟩
    have hnat : B_cut.card ≤ cutZone.card * (2 * d.toNat) := by
      refine (Finset.card_le_card hsub_cut).trans ?_
      rw [Finset.card_filter, Finset.sum_product]
      calc
        ∑ x ∈ cutZone, ∑ y : Sites d L,
            (if (torusGraph d.toNat L).Adj x y then 1 else 0)
          = ∑ x ∈ cutZone,
              (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card :=
            Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
        _ ≤ ∑ _x ∈ cutZone, 2 * d.toNat :=
            Finset.sum_le_sum fun x _ => torus_degLe d.toNat L x
        _ = cutZone.card * (2 * d.toNat) := by rw [Finset.sum_const, smul_eq_mul]
    rw [dim_toReal_eq_nat]
    have hr : (B_cut.card : ℝ) ≤ (cutZone.card : ℝ) * (2 * (d.toNat : ℝ)) := by
      exact_mod_cast hnat
    linarith
  -- Sum `qf (singletMat e.1 e.2) f / 2` over the covering sets
  let term : Sites d L × Sites d L → ℝ := fun e => qf (singletMat e.1 e.2) f / 2
  have hterm_nn : ∀ e, 0 ≤ term e := fun e => by
    dsimp only [term]; rw [Crossover.qf_singletMat]
    exact div_nonneg (Crossover.sngl_nonneg _ _ _) (by norm_num)
  have hterm_le : ∀ e, term e ≤ (1 / 2) * nsq f := fun e => by
    dsimp only [term]; rw [Crossover.qf_singletMat]
    linarith [Crossover.sngl_le_nsq e.1 e.2 f]
  have hsum_union_le : ∀ (A₁ A₂ : Finset (Sites d L × Sites d L)),
      ∑ e ∈ A₁ ∪ A₂, term e ≤ ∑ e ∈ A₁, term e + ∑ e ∈ A₂, term e := by
    intro A₁ A₂
    have hu := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := term)
    have hi : 0 ≤ ∑ e ∈ A₁ ∩ A₂, term e := Finset.sum_nonneg fun e _ => hterm_nn e
    linarith
  have hsum_biU_good :
      ∑ e ∈ goodCells.biUnion (fun i => bonds d L (fullCell l v i)), term e ≤
        ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
    have hdisj_b :
        (goodCells : Set (Sites d L)).PairwiseDisjoint
          (fun i => bonds d L (fullCell l v i)) := by
      intro i₁ _ i₂ _ hne
      change Disjoint (bonds d L (fullCell l v i₁)) (bonds d L (fullCell l v i₂))
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hx₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
      have hx₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [Finset.sum_biUnion hdisj_b]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    unfold singlets; dsimp only [term]; rw [Finset.sum_div]
  have hsE : singlets d E f = ∑ e ∈ bonds d L E, term e := by
    unfold singlets; dsimp only [term]; rw [Finset.sum_div]
  have hsS : singlets d (E \ Y_zone) f = ∑ e ∈ B_sdiff, term e := by
    unfold singlets; dsimp only [term, B_sdiff]; rw [Finset.sum_div]
  have hcard_bound : ∀ B_set : Finset (Sites d L × Sites d L),
      ∑ e ∈ B_set, term e ≤ (1 / 2) * (B_set.card : ℝ) * nsq f := by
    intro B_set
    calc
      ∑ e ∈ B_set, term e ≤ ∑ _e ∈ B_set, (1 / 2) * nsq f :=
        Finset.sum_le_sum fun e _ => hterm_le e
      _ = (1 / 2) * (B_set.card : ℝ) * nsq f := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsE]
  calc
    ∑ e ∈ bonds d L E, term e
      ≤ ∑ e ∈ B_sdiff ∪ B_cross ∪ B_wall ∪ B_cut ∪
          goodCells.biUnion (fun i => bonds d L (fullCell l v i)), term e :=
        Finset.sum_le_sum_of_subset_of_nonneg hbonds_cover fun e _ _ => hterm_nn e
    _ ≤ ∑ e ∈ B_sdiff, term e + ∑ e ∈ B_cross, term e + ∑ e ∈ B_wall, term e +
          ∑ e ∈ B_cut, term e +
          ∑ e ∈ goodCells.biUnion (fun i => bonds d L (fullCell l v i)), term e := by
        have u1 := hsum_union_le (B_sdiff ∪ B_cross ∪ B_wall ∪ B_cut)
          (goodCells.biUnion fun i => bonds d L (fullCell l v i))
        have u2 := hsum_union_le (B_sdiff ∪ B_cross ∪ B_wall) B_cut
        have u3 := hsum_union_le (B_sdiff ∪ B_cross) B_wall
        have u4 := hsum_union_le B_sdiff B_cross
        linarith
    _ ≤ singlets d (E \ Y_zone) f +
          (1 / 2) * (2 * ((boundary d L U₁).card : ℝ)) * nsq f +
          (1 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) * nsq f +
          (1 / 2) * (2 * d.toReal * (cutZone.card : ℝ)) * nsq f +
          ∑ i ∈ goodCells, singlets d (fullCell l v i) f := by
        rw [← hsS]
        have hc1 : (B_cross.card : ℝ) ≤ 2 * ((boundary d L U₁).card : ℝ) := by
          exact_mod_cast hCross_card
        have hc2 : (B_wall.card : ℝ) ≤ ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) := by
          exact_mod_cast hWall_card
        have b1 := (hcard_bound B_cross).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num)) (nsq_nonneg f))
        have b2 := (hcard_bound B_wall).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (by norm_num)) (nsq_nonneg f))
        have b3 := (hcard_bound B_cut).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut_card (by norm_num))
            (nsq_nonneg f))
        linarith only [b1, b2, b3, hsum_biU_good]
    _ ≤ _ := by
        have hbd_nn : 0 ≤ ((boundary d L U₁).card : ℝ) * nsq f :=
          mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg f)
        linarith only [hbd_nn]

/-- A site with a low reading belongs to the unique measured cell with its index. -/
private lemma low_cell_of_mem {v : Sites d L} {Z : Region d L}
    {s : Outcome d L l τ₀ v} {z : Sites d L}
    (hz : z ∈ lowExchangeRegion d L l τ₀ v Z s) :
    fullCell l v (cellIdx l v z) ∈ Reading.lowExchangeCells (parts d L l v) s := by
  obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).1
  obtain ⟨x, rfl⟩ := (mem_parts v).mp (Finset.mem_filter.mp hD).1
  have hidx : cellIdx l v z = cellIdx l v x := (Finset.mem_filter.mp hzD).2
  rw [hidx]
  exact hD

/-- The mask is applied after the complete reading. Cells touching its boundary
or crossing out of the exterior are paid for by the cut-site term. -/
lemma exterior_exchange_fixed (hl : 1 ≤ l) (h4lL : 4 * l + 1 < L) (hτ₀ : 0 < τ₀)
    (E Y_zone U₁ : Region d L) (hcov : E ∩ Y_zone ⊆ U₁) (hU₁_sub_Y : U₁ ⊆ Y_zone)
    (f : Wave d L) (v : Sites d L) :
    (∑ s : Outcome d L l τ₀ v,
      ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Y_zone s f) ω *
        (exchangeDensity d.toNat * (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ))
        ∂allMeasure (Sites d L) (Sites d L)) ≤
    (exchangeDensity d.toNat * (E.card : ℝ) * nsq f - singlets d E f) +
      (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
        (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
        d.toReal * ((((E ∩ Y_zone).filter fun z =>
          ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
        d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
        4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
  have hd_pos := Sec1.dim_toReal_pos d
  have ha_pos := Sec1.exchangeDensity_pos d
  set a_ex := exchangeDensity d.toNat
  have ha_div_le : a_ex / (2 * d.toReal) ≤ 1 := by
    dsimp only [a_ex]
    rw [dim_toReal_eq_nat]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  have hEsdiff_bd_le : ((boundary d L (E \ Y_zone)).card : ℝ) ≤
      ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) := by
    have hsub : boundary d L (E \ Y_zone) ⊆
        boundary d L E ∪ (boundary d L U₁).image Prod.swap := by
      intro e he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hx_sd, hy_nsd⟩ := Finset.mem_product.mp hprod
      obtain ⟨hx_E, hx_nY⟩ := Finset.mem_sdiff.mp hx_sd
      have hy_not : e.2 ∉ E \ Y_zone := Finset.mem_compl.mp hy_nsd
      by_cases hy_E : e.2 ∈ E
      · refine Finset.mem_union_right _ ?_
        have hy_Y : e.2 ∈ Y_zone := by_contra fun hn => hy_not (Finset.mem_sdiff.mpr ⟨hy_E, hn⟩)
        have hy_U₁ : e.2 ∈ U₁ := hcov (Finset.mem_inter.mpr ⟨hy_E, hy_Y⟩)
        have hx_nU₁ : e.1 ∉ U₁ := fun h => hx_nY (hU₁_sub_Y h)
        exact Finset.mem_image.mpr ⟨(e.2, e.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_U₁, Finset.mem_compl.mpr hx_nU₁⟩,
            hadj.symm⟩, by cases e; rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_E, Finset.mem_compl.mpr hy_E⟩, hadj⟩)
    have hnat : (boundary d L (E \ Y_zone)).card ≤
        (boundary d L E).card + (boundary d L U₁).card :=
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    exact_mod_cast hnat
  let cutZone := (E ∩ Y_zone).filter fun z => ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)
  let goodCells := Finset.univ.filter fun i : Sites d L =>
    (fullCell l v i).Nonempty ∧ fullCell l v i ⊆ E ∩ Y_zone
  have hgood_disj : (goodCells : Set (Sites d L)).PairwiseDisjoint (fullCell l v) := by
    intro i₁ _ i₂ _ hne
    change Disjoint (fullCell l v i₁) (fullCell l v i₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  -- Exact cardinality partition of `E`
  have hEY_part : E ∩ Y_zone = cutZone ∪ goodCells.biUnion (fullCell l v) := by
    ext z
    simp only [cutZone, goodCells, Finset.mem_union, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hz
      by_cases hsub_c : fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone
      · exact Or.inr ⟨cellIdx l v z,
          ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, hsub_c⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩
      · exact Or.inl ⟨hz, hsub_c⟩
    · rintro (⟨hz, _⟩ | ⟨i, ⟨_, hsub_c⟩, hzi⟩)
      · exact hz
      · exact hsub_c hzi
  have hcut_disj : Disjoint cutZone (goodCells.biUnion (fullCell l v)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz2
    have heq : cellIdx l v z = i := (Finset.mem_filter.mp hzi).2
    exact (Finset.mem_filter.mp hz1).2 (heq ▸ (Finset.mem_filter.mp hi).2.2)
  have hE_card_eq : (E.card : ℝ) =
      ((E \ Y_zone).card : ℝ) + (cutZone.card : ℝ) +
        ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) := by
    have h1 : E.card = (E \ Y_zone).card + (E ∩ Y_zone).card := by
      rw [add_comm, Finset.card_inter_add_card_sdiff]
    have h2 : (E ∩ Y_zone).card = cutZone.card + ∑ i ∈ goodCells, (fullCell l v i).card := by
      rw [hEY_part, Finset.card_union_of_disjoint hcut_disj,
        Finset.card_biUnion hgood_disj]
    rw [h1, h2]
    push_cast; ring
  have hsum_good_le : ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) ≤ ((E ∩ Y_zone).card : ℝ) := by
    have h2 : (E ∩ Y_zone).card = cutZone.card + ∑ i ∈ goodCells, (fullCell l v i).card := by
      rw [hEY_part, Finset.card_union_of_disjoint hcut_disj,
        Finset.card_biUnion hgood_disj]
    have hr : ((E ∩ Y_zone).card : ℝ) =
        (cutZone.card : ℝ) + ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ) := by
      rw [h2]; push_cast; rfl
    have hc_nn : (0 : ℝ) ≤ (cutZone.card : ℝ) := Nat.cast_nonneg cutZone.card
    linarith only [hr, hc_nn]
  -- Good-cell boundaries are pairwise disjoint subsets of `wallBondsFrom d L l v (E ∩ Y_zone)`
  have hgood_bd_sum :
      ∑ i ∈ goodCells, ((boundary d L (fullCell l v i)).card : ℝ) ≤
        ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) := by
    have hbd_disj :
        (goodCells : Set (Sites d L)).PairwiseDisjoint
          (fun i => boundary d L (fullCell l v i)) := by
      intro i₁ _ i₂ _ hne
      change Disjoint (boundary d L (fullCell l v i₁)) (boundary d L (fullCell l v i₂))
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hx₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
      have hx₂ := (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hbd_sub :
        goodCells.biUnion (fun i => boundary d L (fullCell l v i)) ⊆
          wallBondsFrom d L l v (E ∩ Y_zone) := by
      intro e he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hei
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      have hx_EY : e.1 ∈ E ∩ Y_zone := (Finset.mem_filter.mp hi).2.2 hx
      have hxi : cellIdx l v e.1 = i := (Finset.mem_filter.mp hx).2
      have hyi : cellIdx l v e.2 ≠ i := fun h =>
        (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx_EY, Finset.mem_univ _⟩, hadj, by rw [hxi]; exact hyi.symm⟩
    have hnat : ∑ i ∈ goodCells, (boundary d L (fullCell l v i)).card ≤
        (wallBondsFrom d L l v (E ∩ Y_zone)).card := by
      rw [← Finset.card_biUnion hbd_disj]
      exact Finset.card_le_card hbd_sub
    exact_mod_cast hnat
  -- 5-way bond decomposition of `singlets d E f`
  have hsing_decomp :
      singlets d E f ≤
        singlets d (E \ Y_zone) f +
          (2 * ((boundary d L U₁).card : ℝ) +
            (1 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
            d.toReal * (cutZone.card : ℝ)) * nsq f +
          ∑ i ∈ goodCells, singlets d (fullCell l v i) f :=
    exchange_bond_decomposition l E Y_zone U₁ hcov hU₁_sub_Y v f
  -- Bound `singlets d (E \ Y_zone) f` via `singlets_le_nsq`
  have hsing_sdiff :
      singlets d (E \ Y_zone) f ≤
        (a_ex * ((E \ Y_zone).card : ℝ) +
          ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) +
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
    refine (singlets_le_nsq d (E \ Y_zone) f).trans
      (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f))
    have h1 : a_ex / (2 * d.toReal) * ((boundary d L (E \ Y_zone)).card : ℝ) ≤
        ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ha_div_le).trans hEsdiff_bd_le
    dsimp only [a_ex] at h1 ⊢
    linarith
  -- Apply the smooth reading estimate on every whole cell.
  have hcell_each : ∀ i ∈ goodCells,
      ∑ s : Outcome d L l τ₀ v,
        ((if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
            then a_ex * ((fullCell l v i).card : ℝ) else 0) *
          nsq (readWave d L l τ₀ v Y_zone s f)) -
      (d.toReal * τ₀ * ((fullCell l v i).card : ℝ) +
        ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
      a_ex * ((fullCell l v i).card : ℝ) * nsq f - singlets d (fullCell l v i) f := by
    intro i hi
    exact exchange_fullCell_le hτ₀ hl h4lL v Y_zone (Finset.mem_filter.mp hi).2.1 f
  -- Bound `(lowExchangeRegion ∩ E).card` by `cutZone.card + ∑_{i ∈ goodCells, low} |D_i|`
  have hΩE_le : ∀ s : Outcome d L l τ₀ v,
      (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ) ≤
        (cutZone.card : ℝ) +
          ∑ i ∈ goodCells,
            if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
                then ((fullCell l v i).card : ℝ) else 0 := by
    intro s
    let lowGood := goodCells.filter fun i =>
      fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
    have hsub_Ω : (lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E ⊆
        cutZone ∪ lowGood.biUnion (fullCell l v) := by
      intro z hz
      obtain ⟨hz_Ω, hz_E⟩ := Finset.mem_inter.mp hz
      have hz_EY : z ∈ E ∩ Y_zone :=
        Finset.mem_inter.mpr ⟨hz_E, (Finset.mem_inter.mp hz_Ω).2⟩
      have hlow := low_cell_of_mem hz_Ω
      by_cases hsub_c : fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cellIdx l v z, ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩, hsub_c⟩, hlow⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_EY, hsub_c⟩)
    have hnat : ((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card ≤
        cutZone.card + ∑ i ∈ lowGood, (fullCell l v i).card := by
      refine ((Finset.card_le_card hsub_Ω).trans (Finset.card_union_le _ _)).trans ?_
      refine Nat.add_le_add_left ?_ _
      rw [Finset.card_biUnion (hgood_disj.subset (Finset.filter_subset _ _))]
    have hr : (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ) ≤
        (cutZone.card : ℝ) + ∑ i ∈ lowGood, ((fullCell l v i).card : ℝ) := by
      exact_mod_cast hnat
    refine hr.trans (le_of_eq ?_)
    congr 1
    dsimp only [lowGood]
    rw [Finset.sum_filter]
  -- Integrating the spin labels leaves the squared norm of each branch.
  have hint_lhs : ∀ s : Outcome d L l τ₀ v,
      (∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Y_zone s f) ω *
        (a_ex * (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ))
        ∂allMeasure (Sites d L) (Sites d L)) =
      a_ex * (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ) *
        nsq (readWave d L l τ₀ v Y_zone s f) := by
    intro s
    rw [integral_mul_const, (integral_spinLabelWeight v _).2, mul_comm]
  simp_rw [hint_lhs]
  have hlhs_le :
      ∑ s : Outcome d L l τ₀ v,
        a_ex * (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ) *
          nsq (readWave d L l τ₀ v Y_zone s f) ≤
      a_ex * (cutZone.card : ℝ) * nsq f +
        ∑ i ∈ goodCells, ∑ s : Outcome d L l τ₀ v,
          (if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
              then a_ex * ((fullCell l v i).card : ℝ) else 0) *
            nsq (readWave d L l τ₀ v Y_zone s f) := by
    calc
      ∑ s : Outcome d L l τ₀ v,
          a_ex * (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ) *
            nsq (readWave d L l τ₀ v Y_zone s f)
        ≤ ∑ s : Outcome d L l τ₀ v,
            a_ex * ((cutZone.card : ℝ) +
              ∑ i ∈ goodCells,
                if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
                    then ((fullCell l v i).card : ℝ) else 0) *
              nsq (readWave d L l τ₀ v Y_zone s f) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hΩE_le s) ha_pos.le) (nsq_nonneg _)
      _ = a_ex * (cutZone.card : ℝ) *
            (∑ s : Outcome d L l τ₀ v, nsq (readWave d L l τ₀ v Y_zone s f)) +
          ∑ s : Outcome d L l τ₀ v, ∑ i ∈ goodCells,
            (if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s
                then a_ex * ((fullCell l v i).card : ℝ) else 0) *
              nsq (readWave d L l τ₀ v Y_zone s f) := by
          simp_rw [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.mul_sum, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
            split_ifs <;> ring
      _ = _ := by rw [sum_readWave_nsq hτ₀ v Y_zone f, Finset.sum_comm]
  have hsum_cells := Finset.sum_le_sum hcell_each
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum_cells
  have htau_le : d.toReal * τ₀ *
      (∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) ≤
      d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
  have herr_good_le :
      (d.toReal * τ₀ *
          (∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) +
        ∑ i ∈ goodCells, ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
      (d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
        ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) * nsq f :=
    mul_le_mul_of_nonneg_right (add_le_add htau_le hgood_bd_sum) (nsq_nonneg f)
  have hvol_expand : a_ex * (E.card : ℝ) * nsq f =
      a_ex * ((E \ Y_zone).card : ℝ) * nsq f + a_ex * (cutZone.card : ℝ) * nsq f +
        (a_ex * ∑ i ∈ goodCells, ((fullCell l v i).card : ℝ)) * nsq f := by
    rw [hE_card_eq]; ring
  linarith only [hlhs_le, hsum_cells, herr_good_le, hvol_expand, hsing_decomp, hsing_sdiff]

end WeakExchange.Flex
