-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CloseWeightBond
import Mathlib

/-! # Weighted close-hole estimate at a fixed cell shift for arbitrary Lipschitz cutoffs -/

@[expose] public section
noncomputable section
namespace WeakExchange.CloseWeight

open Outside HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

/-- Explicit kinetic coefficient in the radius-`m` weighted close-hole bound. -/
def closeKinConst : ℝ := 15552 * Exclusion.walkConst 3 1

/-- Explicit Lipschitz-occupation coefficient in the radius-`m` weighted close-hole bound. -/
def closeLipConst : ℝ := 324 + 7776 * Exclusion.walkConst 3 1

/-- Explicit constant in the radius-`m` weighted close-hole bound for `lip ≤ 1804 / q`, `R ≤ q`. -/
def closeRadiusConst : ℝ := max closeKinConst (closeLipConst * 1804 ^ 2)

/-- Explicit constant in the `4 * l` weighted close-hole bound (`C (l / R) ^ 2`). -/
def closeWeightConst : ℝ := 16 * closeRadiusConst

lemma closeKinConst_pos : 0 < closeKinConst := by
  unfold closeKinConst
  have := Exclusion.walkConst_pos 3 1
  positivity

lemma closeLipConst_pos : 0 < closeLipConst := by
  unfold closeLipConst
  have := Exclusion.walkConst_pos 3 1
  positivity

lemma closeRadiusConst_pos : 0 < closeRadiusConst := by
  unfold closeRadiusConst
  exact lt_max_of_lt_left closeKinConst_pos

lemma closeWeightConst_pos : 0 < closeWeightConst := by
  unfold closeWeightConst
  have := closeRadiusConst_pos
  positivity

section SlidingBoxes

variable {L : ℕ} [NeZero L]

private lemma small_cutoff_sum_le (m : ℕ) (ϕ : Sites .d3 L → ℝ) (lip : ℝ)
    (A : Region .d3 L) (g : TJConf (Sites .d3 L) → ℂ) :
    ∑ x ∈ A.filter (fun x => |ϕ x| ≤ 18 * (m : ℝ) * lip),
      ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g ≤
    324 * ((m : ℝ) * lip) ^ 2 * occupation .d3 A g := by
  have hterm : ∀ x ∈ A.filter (fun x => |ϕ x| ≤ 18 * (m : ℝ) * lip),
      ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g ≤
        (324 * ((m : ℝ) * lip) ^ 2) * siteOccupation x g := by
    intro x hx
    have hle : |ϕ x| ≤ 18 * (m : ℝ) * lip := (Finset.mem_filter.mp hx).2
    have hsq : ϕ x ^ 2 ≤ 324 * ((m : ℝ) * lip) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg (ϕ x)) hle 2
      rw [sq_abs] at h1
      linarith [show (18 * (m : ℝ) * lip) ^ 2 = 324 * ((m : ℝ) * lip) ^ 2 by ring]
    exact (mul_le_mul hsq (closeHoleWt_le_siteOccupation m x g)
      (Crude.closeHoleWt_nonneg m x g) (by positivity))
  calc
    (∑ x ∈ A.filter (fun x => |ϕ x| ≤ 18 * (m : ℝ) * lip),
        ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g)
      ≤ ∑ x ∈ A.filter (fun x => |ϕ x| ≤ 18 * (m : ℝ) * lip),
          (324 * ((m : ℝ) * lip) ^ 2) * siteOccupation x g :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ x ∈ A, (324 * ((m : ℝ) * lip) ^ 2) * siteOccupation x g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
          fun x _ _ => mul_nonneg (by positivity) (siteOccupation_nonneg x g)
    _ = 324 * ((m : ℝ) * lip) ^ 2 * occupation .d3 A g := by
        rw [← Finset.mul_sum, sum_siteOccupation_eq A g]

private lemma large_cutoff_sum_le {m : ℕ} (hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (A : Region .d3 L) (g : TJConf (Sites .d3 L) → ℂ) :
    ∑ x ∈ A.filter (fun x => 18 * (m : ℝ) * lip < |ϕ x|),
      ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g ≤
    closeKinConst * (m : ℝ) ^ 2 *
        (∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g) +
      (7776 * Exclusion.walkConst 3 1) * ((m : ℝ) * lip) ^ 2 *
        occupation .d3 (thicken .d3 (2 * (m : ℝ)) A) g := by
  classical
  set s : ℕ := 2 * m + 1
  let ℓ : Fin Dim.d3.toNat → ℕ := fun _ => s
  have hs_pos : 0 < s := by unfold s; omega
  have hL2 : 2 ≤ L := by omega
  let A_large : Region .d3 L := A.filter (fun x => 18 * (m : ℝ) * lip < |ϕ x|)
  let U : Region .d3 L := Finset.univ.filter fun c => (cube s c ∩ A_large).Nonempty
  have hc_bounds : ∀ c ∈ U, ∀ y ∈ cube s c,
      ϕ y ^ 2 ≤ (9 / 4) * ϕ c ^ 2 ∧ (9 / 4) * ϕ c ^ 2 ≤ 9 * ϕ y ^ 2 := by
    intro c hcU y hy
    rcases (Finset.mem_filter.mp hcU).2 with ⟨x₀, hx₀⟩
    rcases Finset.mem_inter.mp hx₀ with ⟨hx₀c, hx₀A⟩
    exact large_cube_phi_sq_bounds hm hL ϕ hlip hx₀c (Finset.mem_filter.mp hx₀A).2 hy
  have hcount : ∀ (η : TJConf (Sites .d3 L)) (x : Sites .d3 L),
      x ∈ A_large → η x = none →
      (∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m) →
      (m + 1) ^ 3 ≤
        (U.filter fun c => 2 ≤ boxHoles c ℓ η ∧ x ∈ cube s c).card := by
    intro η x hxA hx_none ⟨z, hz_hole, hzx, hdist⟩
    let base : Sites .d3 L := fun j => if (z j - x j).val ≤ m then x j else z j
    have hbase : ∀ j : Fin Dim.d3.toNat,
        (x j - base j).val ≤ m ∧ (z j - base j).val ≤ m := by
      intro j
      have hcj : Whitney.coordDist (z j) (x j) ≤ m := by
        rw [Whitney.torusMaxDist_comm] at hdist
        exact (Whitney.coordDist_le_torusMaxDist z x j).trans hdist
      dsimp [base]
      by_cases hle : (z j - x j).val ≤ m
      · simp [hle]
      · simp only [hle, ↓reduceIte, sub_self, ZMod.val_zero, Nat.zero_le, and_true]
        unfold Whitney.coordDist at hcj
        have hhi : L - (z j - x j).val ≤ m := by omega
        have hne : z j - x j ≠ 0 := fun h0 => by simp [h0] at hle
        let _ : NeZero (z j - x j) := ⟨hne⟩
        rw [show x j - z j = -(z j - x j) by ring, ZMod.val_neg_of_ne_zero]
        exact hhi
    let T : Finset (Fin Dim.d3.toNat → ℕ) :=
      Fintype.piFinset fun _ : Fin Dim.d3.toNat => Finset.range (m + 1)
    have hT_card : T.card = (m + 1) ^ 3 := by
      unfold T
      rw [Fintype.card_piFinset_const, Finset.card_range]
      rfl
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn
      (fun t : Fin Dim.d3.toNat → ℕ => fun j => base j - (t j : ZMod L))
      (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    · have ht_lt : ∀ j, t j ≤ m := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht j))
      set c : Sites .d3 L := fun j => base j - (t j : ZMod L)
      have hx_cube : x ∈ cube s c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hsum : (x j - base j).val + t j < s := by
          have := (hbase j).1; have := ht_lt j; unfold s; omega
        have hcast : x j - c j = (((x j - base j).val + t j : ℕ) : ZMod L) := by
          dsimp [c]
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          ring
        rw [hcast, ZMod.val_natCast_of_lt (hsum.trans_le hL)]
        exact hsum
      have hz_cube : z ∈ cube s c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hsum : (z j - base j).val + t j < s := by
          have := (hbase j).2; have := ht_lt j; unfold s; omega
        have hcast : z j - c j = (((z j - base j).val + t j : ℕ) : ZMod L) := by
          dsimp [c]
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          ring
        rw [hcast, ZMod.val_natCast_of_lt (hsum.trans_le hL)]
        exact hsum
      have hcU : c ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.mpr ⟨hx_cube, hxA⟩⟩⟩
      have hbh : 2 ≤ boxHoles c ℓ η := by
        rw [Exclusion.boxHoles_eq c (fun _ => hL) η, image_boxPt_eq_cube hL c]
        have hpair : ({x, z} : Finset (Sites .d3 L)) ⊆ holes η ∩ cube s c := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_inter.mpr ⟨Exclusion.mem_holes.mpr hx_none, hx_cube⟩
          · rw [Finset.mem_singleton.mp hw']
            exact Finset.mem_inter.mpr ⟨hz_hole, hz_cube⟩
        have hcard2 : ({x, z} : Finset (Sites .d3 L)).card = 2 :=
          Finset.card_pair hzx.symm
        rw [← hcard2]
        exact Finset.card_le_card hpair
      exact Finset.mem_filter.mpr ⟨hcU, hbh, hx_cube⟩
    · funext j
      have hj := congrFun heq j
      have hcast : (t₁ j : ZMod L) = (t₂ j : ZMod L) := by linear_combination -hj
      have h1 : t₁ j < L :=
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht₁ j)).trans_le (by unfold s at hL; omega)
      have h2 : t₂ j < L :=
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht₂ j)).trans_le (by unfold s at hL; omega)
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hpoint_η : ∀ η : TJConf (Sites .d3 L),
      ((m + 1 : ℝ) ^ 3) *
        (∑ x ∈ A_large,
          if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m
          then ϕ x ^ 2 else 0) ≤
        ∑ c ∈ U, (9 / 4) * ϕ c ^ 2 *
          (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) := by
    intro η
    have hrhs_eq :
        ∑ c ∈ U, (9 / 4) * ϕ c ^ 2 *
            (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) =
          ∑ x ∈ holes η, ∑ c ∈ U,
            if 2 ≤ boxHoles c ℓ η ∧ x ∈ cube s c then (9 / 4) * ϕ c ^ 2 else 0 := by
      have hbh_expand : ∀ c ∈ U,
          (9 / 4) * ϕ c ^ 2 *
              (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) =
            ∑ x ∈ holes η,
              if 2 ≤ boxHoles c ℓ η ∧ x ∈ cube s c then (9 / 4) * ϕ c ^ 2 else 0 := by
        intro c _
        rw [Exclusion.boxHoles_eq c (fun _ => hL) η, image_boxPt_eq_cube hL c]
        by_cases h2 : 2 ≤ (holes η ∩ cube s c).card
        · rw [ite_eq_left h2]
          have hcard : ((holes η ∩ cube s c).card : ℝ) =
              ∑ x ∈ holes η, if x ∈ cube s c then (1 : ℝ) else 0 := by
            rw [← Finset.filter_mem_eq_inter, ← Finset.sum_boole]
          rw [hcard, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by simp [h2]
        · rw [ite_eq_right h2, mul_zero]
          symm
          exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => h2 h.1
      rw [Finset.sum_congr rfl hbh_expand, Finset.sum_comm]
    rw [hrhs_eq, Finset.mul_sum]
    have hsub_sum :
        ∑ x ∈ A_large,
            ((m + 1 : ℝ) ^ 3) *
              (if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m
               then ϕ x ^ 2 else 0) =
          ∑ x ∈ A_large ∩ holes η,
            ((m + 1 : ℝ) ^ 3) *
              (if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m
               then ϕ x ^ 2 else 0) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x _ hnot => ?_
      have hne : η x ≠ none := fun hn =>
        hnot (Finset.mem_inter.mpr ⟨‹_›, Exclusion.mem_holes.mpr hn⟩)
      simp [hne]
    rw [hsub_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun x _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    rcases Finset.mem_inter.mp hx with ⟨hxA, _⟩
    by_cases hcond : η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m
    · rw [ite_eq_left hcond]
      have hcard_le : ((m + 1 : ℝ) ^ 3) * ϕ x ^ 2 ≤
          ((U.filter fun c => 2 ≤ boxHoles c ℓ η ∧ x ∈ cube s c).card : ℝ) * ϕ x ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount η x hxA hcond.1 hcond.2) (sq_nonneg _)
      have hfilt_eq :
          ((U.filter fun c => 2 ≤ boxHoles c ℓ η ∧ x ∈ cube s c).card : ℝ) * ϕ x ^ 2 =
            ∑ c ∈ U, if 2 ≤ boxHoles c ℓ η ∧ x ∈ cube s c then ϕ x ^ 2 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine hcard_le.trans (hfilt_eq.le.trans ?_)
      refine Finset.sum_le_sum fun c hcU => ?_
      split_ifs with hc_mem
      · exact (hc_bounds c hcU x hc_mem.2).1
      · exact le_rfl
    · rw [ite_eq_right hcond, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hlhs_le :
      ((m + 1 : ℝ) ^ 3) * (∑ x ∈ A_large, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) ≤
        ∑ c ∈ U, (9 / 4) * ϕ c ^ 2 *
          (∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2) := by
    have hswap :
        ((m + 1 : ℝ) ^ 3) * (∑ x ∈ A_large, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) =
          ∑ η, (((m + 1 : ℝ) ^ 3) *
            (∑ x ∈ A_large,
              if η x = none ∧ ∃ z ∈ holes η, z ≠ x ∧ torusMaxDist x z ≤ m
              then ϕ x ^ 2 else 0)) * ‖g η‖ ^ 2 := by
      unfold Crude.closeHoleWt
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hswap]
    refine (Finset.sum_le_sum fun η _ =>
      mul_le_mul_of_nonneg_right (hpoint_η η) (sq_nonneg _)).trans (le_of_eq ?_)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => by ring
  have hexcl : ∀ c ∈ U,
      (9 / 4) * ϕ c ^ 2 *
          (∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2) ≤
        (2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
          ((9 / 4) * ϕ c ^ 2 * kinBox (stdSign _) c ℓ g) := by
    intro c _
    have hbox := Exclusion.box_exclusion_const (d := Dim.d3.toNat) (κ := 1) (by decide)
      (stdSign _) c ℓ s g
      (fun _ => ⟨by dsimp [ℓ, s]; omega, hL, le_rfl⟩)
      (fun _ _ => by dsimp [ℓ, s]; omega)
    have hpos : 0 < 2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2 := by
      have := Exclusion.walkConst_pos 3 1
      positivity
    have hmul := mul_le_mul_of_nonneg_left hbox hpos.le
    have hcancel : (2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
        ((2 * Exclusion.walkConst 3 1)⁻¹ / (s : ℝ) ^ 2) = 1 := by
      have hw : Exclusion.walkConst 3 1 ≠ 0 := (Exclusion.walkConst_pos 3 1).ne'
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      field_simp
    have hbox' :
        ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2 ≤
          2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2 * kinBox (stdSign _) c ℓ g := by
      calc
        ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2
          = ((2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
              ((2 * Exclusion.walkConst 3 1)⁻¹ / (s : ℝ) ^ 2)) *
              ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2 := by
            rw [hcancel, one_mul]
        _ = (2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
              ((2 * Exclusion.walkConst 3 1)⁻¹ / (s : ℝ) ^ 2 *
                ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2) := by
            ring
        _ ≤ 2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2 * kinBox (stdSign _) c ℓ g := hmul
    calc
      (9 / 4) * ϕ c ^ 2 *
          (∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖g η‖ ^ 2)
        ≤ (9 / 4) * ϕ c ^ 2 *
            (2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2 * kinBox (stdSign _) c ℓ g) :=
          mul_le_mul_of_nonneg_left hbox' (by positivity)
      _ = (2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
            ((9 / 4) * ϕ c ^ 2 * kinBox (stdSign _) c ℓ g) := by ring
  let K_raw : ℝ := ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g
  let O₂ : ℝ := occupation .d3 (thicken .d3 (2 * (m : ℝ)) A) g
  have hK_raw_nn : 0 ≤ K_raw :=
    Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg _ _ _ _ _
  have hO₂_nn : 0 ≤ O₂ := by
    dsimp only [O₂]
    rw [← sum_siteOccupation_eq]
    exact Finset.sum_nonneg fun x _ => siteOccupation_nonneg x g
  have hmem_thicken : ∀ c ∈ U, ∀ w ∈ boxIdx ℓ,
      boxPt c w ∈ thicken .d3 (2 * (m : ℝ)) A := by
    intro c hcU w hw
    rcases (Finset.mem_filter.mp hcU).2 with ⟨x₀, hx₀⟩
    rcases Finset.mem_inter.mp hx₀ with ⟨hx₀c, hx₀A⟩
    have hx₀_in_A : x₀ ∈ A := (Finset.mem_filter.mp hx₀A).1
    have hwc : boxPt c w ∈ cube s c := by
      rw [← image_boxPt_eq_cube hL c]
      exact Finset.mem_image_of_mem _ hw
    have hlt := Whitney.torusMaxDist_lt_of_mem_cube hs_pos hL hwc hx₀c
    have hle_nat : torusMaxDist (boxPt c w) x₀ ≤ 2 * m := by unfold s at hlt; omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x₀, hx₀_in_A, by exact_mod_cast hle_nat⟩
  have hocc_shift : ∀ w ∈ boxIdx ℓ,
      ∑ c ∈ U, siteOccupation (boxPt c w) g ≤ O₂ := by
    intro w hw
    dsimp only [O₂]
    rw [← sum_siteOccupation_eq (thicken .d3 (2 * (m : ℝ)) A) g]
    have hinj : Set.InjOn (fun c : Sites .d3 L => boxPt c w) (U : Set (Sites .d3 L)) := by
      intro c₁ _ c₂ _ heq
      funext i
      exact add_right_cancel (congrFun heq i)
    rw [← Finset.sum_image (f := fun y => siteOccupation y g) (fun c₁ h₁ c₂ h₂ h => hinj h₁ h₂ h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      (fun y _ _ => siteOccupation_nonneg y g)
    rcases Finset.mem_image.mp hy with ⟨c, hcU, rfl⟩
    exact hmem_thicken c hcU w hw
  have hwkin_sum :
      ∑ c ∈ U, (9 / 4) * ϕ c ^ 2 * kinBox (stdSign _) c ℓ g ≤
        3 * (s : ℝ) ^ 3 * (36 * K_raw + 18 * lip ^ 2 * O₂) := by
    unfold kinBox
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep_v : ∀ v ∈ boxIdx ℓ,
        ∑ c ∈ U, ∑ j : Fin Dim.d3.toNat,
          (9 / 4) * ϕ c ^ 2 *
            (if v j + 1 < ℓ j then
              ordCost (stdSign _) (boxPt c v) (boxPt c (v + Pi.single j 1)) g +
                ordCost (stdSign _) (boxPt c (v + Pi.single j 1)) (boxPt c v) g
             else 0) ≤
          3 * (36 * K_raw + 18 * lip ^ 2 * O₂) := by
      intro v hv
      rw [Finset.sum_comm]
      have hstep_j : ∀ j : Fin Dim.d3.toNat,
          ∑ c ∈ U,
            (9 / 4) * ϕ c ^ 2 *
              (if v j + 1 < ℓ j then
                ordCost (stdSign _) (boxPt c v) (boxPt c (v + Pi.single j 1)) g +
                  ordCost (stdSign _) (boxPt c (v + Pi.single j 1)) (boxPt c v) g
               else 0) ≤
            36 * K_raw + 18 * lip ^ 2 * O₂ := by
        intro j
        by_cases hj : v j + 1 < ℓ j
        · simp only [hj, ↓reduceIte]
          let v' : Fin Dim.d3.toNat → ℕ := v + Pi.single j 1
          have hv' : v' ∈ boxIdx ℓ := by
            dsimp [v']
            rw [Exclusion.add_single_eq_update]
            exact Exclusion.update_mem_boxIdx hv hj
          have hadj_c : ∀ c : Sites .d3 L,
              (torusGraph Dim.d3.toNat L).Adj (boxPt c v) (boxPt c v') := by
            intro c
            have heq : boxPt c v' = boxPt c v + Pi.single j 1 := by
              funext i
              by_cases hij : i = j
              · subst hij; simp [v', boxPt]; ring
              · simp [v', boxPt, Pi.single_eq_of_ne hij]
            rw [heq]
            exact adj_add_single hL2 (boxPt c v) j
          have hbond_c : ∀ c ∈ U,
              (9 / 4) * ϕ c ^ 2 *
                (ordCost (stdSign _) (boxPt c v) (boxPt c v') g +
                  ordCost (stdSign _) (boxPt c v') (boxPt c v) g) ≤
              18 * weightedOrdCost (stdSign _) ϕ (boxPt c v) (boxPt c v') g +
                18 * weightedOrdCost (stdSign _) ϕ (boxPt c v') (boxPt c v) g +
                9 * lip ^ 2 * siteOccupation (boxPt c v') g +
                9 * lip ^ 2 * siteOccupation (boxPt c v) g := by
            intro c hcU
            have hvc : boxPt c v ∈ cube s c := by
              rw [← image_boxPt_eq_cube hL c]
              exact Finset.mem_image_of_mem _ hv
            have hv'c : boxPt c v' ∈ cube s c := by
              rw [← image_boxPt_eq_cube hL c]
              exact Finset.mem_image_of_mem _ hv'
            have hb1 := (hc_bounds c hcU (boxPt c v) hvc).2
            have hb2 := (hc_bounds c hcU (boxPt c v') hv'c).2
            have ho1 := Plaquette.ordCost_nonneg (stdSign (Sites .d3 L)) (boxPt c v) (boxPt c v') g
            have ho2 := Plaquette.ordCost_nonneg (stdSign (Sites .d3 L)) (boxPt c v') (boxPt c v) g
            have hm1 := mul_le_mul_of_nonneg_right hb1 ho1
            have hm2 := mul_le_mul_of_nonneg_right hb2 ho2
            have hw1 := phi_sq_ordCost_le ϕ (hlip _ _ (hadj_c c)) g
            have hw2 := phi_sq_ordCost_le ϕ (hlip _ _ (hadj_c c).symm) g
            change (9 / 4) * ϕ c ^ 2 *
                (ordCost (stdSign (Sites .d3 L)) (boxPt c v) (boxPt c v') g +
                  ordCost (stdSign (Sites .d3 L)) (boxPt c v') (boxPt c v) g) ≤ _
            linarith
          have hdir1 : ∑ c ∈ U, weightedOrdCost (stdSign _) ϕ (boxPt c v) (boxPt c v') g ≤ K_raw := by
            let g₁ : Sites .d3 L → Sites .d3 L × Sites .d3 L :=
              fun c => (boxPt c v, boxPt c v')
            have hinj₁ : Set.InjOn g₁ (U : Set (Sites .d3 L)) := by
              intro c₁ _ c₂ _ heq
              funext i
              exact add_right_cancel (congrFun (congrArg Prod.fst heq) i)
            have hsub₁ : U.image g₁ ⊆ bonds .d3 L Finset.univ := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj_c c⟩
            rw [← Finset.sum_image (f := fun e : Sites .d3 L × Sites .d3 L =>
              weightedOrdCost (stdSign _) ϕ e.1 e.2 g) (fun c₁ h₁ c₂ h₂ h => hinj₁ h₁ h₂ h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub₁
              fun e _ _ => weightedOrdCost_nonneg _ _ _ _ _
          have hdir2 : ∑ c ∈ U, weightedOrdCost (stdSign _) ϕ (boxPt c v') (boxPt c v) g ≤ K_raw := by
            let g₂ : Sites .d3 L → Sites .d3 L × Sites .d3 L :=
              fun c => (boxPt c v', boxPt c v)
            have hinj₂ : Set.InjOn g₂ (U : Set (Sites .d3 L)) := by
              intro c₁ _ c₂ _ heq
              funext i
              exact add_right_cancel (congrFun (congrArg Prod.snd heq) i)
            have hsub₂ : U.image g₂ ⊆ bonds .d3 L Finset.univ := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (hadj_c c).symm⟩
            rw [← Finset.sum_image (f := fun e : Sites .d3 L × Sites .d3 L =>
              weightedOrdCost (stdSign _) ϕ e.1 e.2 g) (fun c₁ h₁ c₂ h₂ h => hinj₂ h₁ h₂ h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub₂
              fun e _ _ => weightedOrdCost_nonneg _ _ _ _ _
          have hsum_c := Finset.sum_le_sum hbond_c
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_c
          have hoc1 := mul_le_mul_of_nonneg_left (hocc_shift v' hv') (show 0 ≤ 9 * lip ^ 2 by positivity)
          have hoc2 := mul_le_mul_of_nonneg_left (hocc_shift v hv) (show 0 ≤ 9 * lip ^ 2 by positivity)
          linarith
        · simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          positivity
      refine (Finset.sum_le_sum fun j _ => hstep_j j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (Dim.d3.toNat : ℝ) * (36 * K_raw + 18 * lip ^ 2 * O₂) = _
      norm_num [Dim.toNat]
    have hbox_card : (boxIdx ℓ).card = s ^ 3 := by
      unfold boxIdx ℓ
      rw [Fintype.card_piFinset_const, Finset.card_range]
      rfl
    refine (Finset.sum_le_sum hstep_v).trans (le_of_eq ?_)
    rw [Finset.sum_const, hbox_card, nsmul_eq_mul, Nat.cast_pow]
    ring
  have hcomb :
      ((m + 1 : ℝ) ^ 3) * (∑ x ∈ A_large, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) ≤
        (2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
          (3 * (s : ℝ) ^ 3 * (36 * K_raw + 18 * lip ^ 2 * O₂)) := by
    refine hlhs_le.trans ((Finset.sum_le_sum hexcl).trans ?_)
    rw [← Finset.mul_sum]
    have := Exclusion.walkConst_pos 3 1
    exact mul_le_mul_of_nonneg_left hwkin_sum (by positivity)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) ^ 3 := by positivity
  rw [← le_div_iff₀' hm1_pos] at hcomb
  refine hcomb.trans ?_
  have hs_le_2m1 : (s : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
    have : s ≤ 2 * (m + 1) := by unfold s; omega
    exact_mod_cast this
  have hpow_ratio : ((s : ℝ) ^ 3) / ((m + 1 : ℝ) ^ 3) ≤ 8 := by
    rw [div_le_iff₀ hm1_pos]
    calc
      (s : ℝ) ^ 3 ≤ (2 * ((m : ℝ) + 1)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_2m1 3
      _ = 8 * ((m + 1 : ℝ) ^ 3) := by ring
  have hs_sq : (s : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
    have hs3m : (s : ℝ) ≤ 3 * (m : ℝ) := by
      have : s ≤ 3 * m := by unfold s; omega
      exact_mod_cast this
    calc
      (s : ℝ) ^ 2 ≤ (3 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs3m 2
      _ = 9 * (m : ℝ) ^ 2 := by ring
  have hW_pos := Exclusion.walkConst_pos 3 1
  have hB_nn : 0 ≤ 36 * K_raw + 18 * lip ^ 2 * O₂ := by positivity
  have hprod : (s : ℝ) ^ 2 * (((s : ℝ) ^ 3) / ((m + 1 : ℝ) ^ 3)) ≤ 9 * (m : ℝ) ^ 2 * 8 :=
    mul_le_mul hs_sq hpow_ratio (by positivity) (by positivity)
  have hrew :
      ((2 * Exclusion.walkConst 3 1 * (s : ℝ) ^ 2) *
          (3 * (s : ℝ) ^ 3 * (36 * K_raw + 18 * lip ^ 2 * O₂))) / ((m + 1 : ℝ) ^ 3) =
        (6 * Exclusion.walkConst 3 1) *
          ((s : ℝ) ^ 2 * (((s : ℝ) ^ 3) / ((m + 1 : ℝ) ^ 3))) *
          (36 * K_raw + 18 * lip ^ 2 * O₂) := by
    ring
  rw [hrew]
  calc
    (6 * Exclusion.walkConst 3 1) *
        ((s : ℝ) ^ 2 * (((s : ℝ) ^ 3) / ((m + 1 : ℝ) ^ 3))) *
        (36 * K_raw + 18 * lip ^ 2 * O₂)
      ≤ (6 * Exclusion.walkConst 3 1) * (9 * (m : ℝ) ^ 2 * 8) *
          (36 * K_raw + 18 * lip ^ 2 * O₂) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by positivity)) hB_nn
    _ = closeKinConst * (m : ℝ) ^ 2 * K_raw +
          (7776 * Exclusion.walkConst 3 1) * ((m : ℝ) * lip) ^ 2 * O₂ := by
        unfold closeKinConst
        ring

/-- **Arbitrary-Lipschitz Weighted Close-Hole Bound at Radius `m`**:
for any cutoff `ϕ` supported in `A` with nearest-neighbor Lipschitz constant `lip`,
the close-hole sum `closeSum m g ϕ` of `FixedShift.family g ϕ` at distance `m`
(`1 ≤ m`, `2 * m + 1 ≤ L`, `(2 * m : ℝ) ≤ r`) is bounded by
`closeKinConst * (m / R) ^ 2 * weightedKinetic .d3 R ϕ g + closeLipConst * (m * lip) ^ 2 * occupation .d3 (thicken .d3 r A) g`. -/
theorem closeSum_le_of_lip {m : ℕ} (hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    {R r lip : ℝ} (hR : 0 < R) (hr : 2 * (m : ℝ) ≤ r)
    (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    closeSum m g ϕ ≤
      closeKinConst * ((m : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ g +
        closeLipConst * ((m : ℝ) * lip) ^ 2 * occupation .d3 (thicken .d3 r A) g := by
  classical
  rw [closeSum_eq_weighted_closeHoleWt]
  have hrest :
      (∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) =
        ∑ x ∈ A, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g := by
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hxA => ?_
    have h0 : ϕ x = 0 := by_contra fun hne => hxA (hsupp x hne)
    simp [h0]
  have hsplit :
      (∑ x ∈ A, ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) =
        (∑ x ∈ A.filter (fun x => |ϕ x| ≤ 18 * (m : ℝ) * lip),
          ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) +
        (∑ x ∈ A.filter (fun x => 18 * (m : ℝ) * lip < |ϕ x|),
          ϕ x ^ 2 * Crude.closeHoleWt .d3 m x g) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun x => |ϕ x| ≤ 18 * (m : ℝ) * lip)]
    congr 2
    ext x
    simp [not_le]
  rw [hrest, hsplit]
  have hsmall := small_cutoff_sum_le m ϕ lip A g
  have hlarge := large_cutoff_sum_le hm hL ϕ hlip A g
  have hr_nn : 0 ≤ r := le_trans (by positivity) hr
  have hocc_A : occupation .d3 A g ≤ occupation .d3 (thicken .d3 r A) g :=
    occupation_mono (Crude.self_subset_thicken hr_nn A) g
  have hocc_2m :
      occupation .d3 (thicken .d3 (2 * (m : ℝ)) A) g ≤ occupation .d3 (thicken .d3 r A) g :=
    occupation_mono (thicken_mono hr A) g
  have hkin_eq :
      closeKinConst * (m : ℝ) ^ 2 *
          (∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g) =
        closeKinConst * ((m : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ g := by
    unfold weightedKinetic
    field_simp [hR.ne']
  have hsmall' :
      324 * ((m : ℝ) * lip) ^ 2 * occupation .d3 A g ≤
        324 * ((m : ℝ) * lip) ^ 2 * occupation .d3 (thicken .d3 r A) g :=
    mul_le_mul_of_nonneg_left hocc_A (by positivity)
  have hW_pos := Exclusion.walkConst_pos 3 1
  have hlarge_occ :
      (7776 * Exclusion.walkConst 3 1) * ((m : ℝ) * lip) ^ 2 *
          occupation .d3 (thicken .d3 (2 * (m : ℝ)) A) g ≤
        (7776 * Exclusion.walkConst 3 1) * ((m : ℝ) * lip) ^ 2 *
          occupation .d3 (thicken .d3 r A) g :=
    mul_le_mul_of_nonneg_left hocc_2m (by positivity)
  unfold closeLipConst
  linarith

/-- **Radius-`m` Weighted Close-Hole Bound for `lip ≤ 1804 / q`, `R ≤ q`**:
usable directly at every distance `m` (`1 ≤ m`, `2 * m + 1 ≤ L`, `2 * m ≤ r`),
including `m = 2`, `m = ρ ≤ l`, `m = 2 * l` in the angle transport estimates
and `m = 4 * l` in the marked-site estimate. -/
theorem closeSum_le {m : ℕ} (hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    {R q r lip : ℝ} (hR : 0 < R) (hq : R ≤ q) (hr : 2 * (m : ℝ) ≤ r)
    (hlip_q : lip ≤ 1804 / q)
    (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    closeSum m g ϕ ≤
      closeRadiusConst * ((m : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) := by
  have hbase := closeSum_le_of_lip hm hL hR hr ϕ A hsupp hlip g
  have hlip_nn : 0 ≤ lip := lip_nonneg_of_adj (by omega) ϕ hlip
  have hq_pos : 0 < q := hR.trans_le hq
  have hlip_R : lip ≤ 1804 / R :=
    hlip_q.trans (div_le_div_of_nonneg_left (by norm_num) hR hq)
  have hml_sq : ((m : ℝ) * lip) ^ 2 ≤ 1804 ^ 2 * ((m : ℝ) / R) ^ 2 := by
    have hml : (m : ℝ) * lip ≤ 1804 * ((m : ℝ) / R) := by
      calc
        (m : ℝ) * lip ≤ (m : ℝ) * (1804 / R) :=
          mul_le_mul_of_nonneg_left hlip_R (Nat.cast_nonneg m)
        _ = 1804 * ((m : ℝ) / R) := by ring
    calc
      ((m : ℝ) * lip) ^ 2 ≤ (1804 * ((m : ℝ) / R)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hml 2
      _ = 1804 ^ 2 * ((m : ℝ) / R) ^ 2 := by ring
  have hK_nn : 0 ≤ weightedKinetic .d3 R ϕ g := weightedKinetic_nonneg R ϕ g
  have hO_nn : 0 ≤ occupation .d3 (thicken .d3 r A) g := by
    rw [← sum_siteOccupation_eq]
    exact Finset.sum_nonneg fun x _ => siteOccupation_nonneg x g
  have h1 : closeKinConst ≤ closeRadiusConst := le_max_left _ _
  have h2 : closeLipConst * 1804 ^ 2 ≤ closeRadiusConst := le_max_right _ _
  have hk_le :
      closeKinConst * ((m : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ g ≤
        closeRadiusConst * ((m : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ g :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hK_nn
  have ho_le :
      closeLipConst * ((m : ℝ) * lip) ^ 2 * occupation .d3 (thicken .d3 r A) g ≤
        closeRadiusConst * ((m : ℝ) / R) ^ 2 * occupation .d3 (thicken .d3 r A) g := by
    have h3 := mul_le_mul_of_nonneg_left hml_sq closeLipConst_pos.le
    have h4 : closeLipConst * (1804 ^ 2 * ((m : ℝ) / R) ^ 2) ≤
        closeRadiusConst * ((m : ℝ) / R) ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (h3.trans h4) hO_nn
  linarith

/-- Rescaled `R ^ 2 * closeSum m g ϕ` form of `closeSum_le`. -/
theorem mul_sq_closeSum_le {m : ℕ} (hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    {R q r lip : ℝ} (hR : 0 < R) (hq : R ≤ q) (hr : 2 * (m : ℝ) ≤ r)
    (hlip_q : lip ≤ 1804 / q)
    (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    R ^ 2 * closeSum m g ϕ ≤
      closeRadiusConst * (m : ℝ) ^ 2 *
        (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) := by
  have h := mul_le_mul_of_nonneg_left
    (closeSum_le hm hL hR hq hr hlip_q ϕ A hsupp hlip g) (sq_nonneg R)
  refine h.trans (le_of_eq ?_)
  field_simp [hR.ne']

open Classical in
/-- **Weighted Close-Hole Estimate at Distance `4 * l`**:
for any cutoff `ϕ` supported in `A` with nearest-neighbor Lipschitz constant `lip ≤ 1804 / q`,
`0 < R ≤ q`, `1 ≤ l`, `8 * l + 1 ≤ L`, and `8 * (l : ℝ) ≤ r`, the squared weight of `x`
with another hole within distance `4 * l` in `FixedShift.family g ϕ` is bounded by
`closeWeightConst * (l / R) ^ 2 * (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g)`. -/
theorem weighted_close_hole_le {l : ℕ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L)
    {R q r lip : ℝ} (hR : 0 < R) (hq : R ≤ q) (hr : 8 * (l : ℝ) ≤ r)
    (hlip_q : lip ≤ 1804 / q)
    (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) ≤
      closeWeightConst * ((l : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) := by
  have hm : 1 ≤ 4 * l := by omega
  have hLm : 2 * (4 * l) + 1 ≤ L := by omega
  have hrm : 2 * ((4 * l : ℕ) : ℝ) ≤ r := by push_cast; linarith
  have h := closeSum_le hm hLm hR hq hrm hlip_q ϕ A hsupp hlip g
  unfold closeSum at h
  refine h.trans (le_of_eq ?_)
  unfold closeWeightConst
  push_cast
  ring

open Classical in
/-- **Weighted Close-Hole Estimate at Fixed Shift `v` in `FixedTests` Form**:
matches the exact hypotheses and right-hand budget
`B = weightedKinetic .d3 R ϕ g + (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g + occupation .d3 (thicken .d3 r A) g`
of `FixedShift.tests` at each shift `v`. -/
theorem weighted_close_hole_fixedTests_le {l : ℕ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L)
    {R q r lip : ℝ} (hR : 0 < R) (hq : R ≤ q) (hr : 8 * (l : ℝ) ≤ r)
    (hlip_q : lip ≤ 1804 / q)
    (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (_hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
    (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) ≤
      closeWeightConst * ((l : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g +
          (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
          occupation .d3 (thicken .d3 r A) g) := by
  have hbase := weighted_close_hole_le hl hL hR hq hr hlip_q ϕ A hsupp hlip g
  have hwall_nn : 0 ≤ (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g :=
    mul_nonneg (Nat.cast_nonneg l) (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hcoef_nn : 0 ≤ closeWeightConst * ((l : ℝ) / R) ^ 2 :=
    mul_nonneg closeWeightConst_pos.le (sq_nonneg _)
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hcoef_nn)
  linarith

omit [NeZero L] in
/-- Specialization of `weighted_close_hole_le` and `closeSum_le` to the thickened radius
`r = (loopLen 3 (2 * l) : ℝ)` and natural period `q : ℕ` (`R ≤ (q : ℝ)`) used in `LocalTests`. -/
lemma eight_mul_le_loopLen (l : ℕ) : 8 * (l : ℝ) ≤ (loopLen 3 (2 * l) : ℝ) := by
  have hnat : 8 * l ≤ loopLen 3 (2 * l) := by
    unfold loopLen
    omega
  exact_mod_cast hnat

open Classical in
theorem weighted_close_hole_loopLen_le {l q : ℕ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L)
    {R lip : ℝ} (hR : 0 < R) (hq : R ≤ (q : ℝ)) (hlip_q : lip ≤ 1804 / (q : ℝ))
    (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
    (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) ≤
      closeWeightConst * ((l : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g +
          occupation .d3 (thicken .d3 (loopLen 3 (2 * l) : ℝ) A) g) ∧
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) ≤
      closeWeightConst * ((l : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g +
          (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
          occupation .d3 (thicken .d3 (loopLen 3 (2 * l) : ℝ) A) g) :=
  ⟨weighted_close_hole_le hl hL hR hq (eight_mul_le_loopLen l) hlip_q ϕ A hsupp hlip g,
   weighted_close_hole_fixedTests_le hl hL hR hq (eight_mul_le_loopLen l) hlip_q v ϕ hϕ A hsupp hlip g⟩

open Classical in
/-- Radius-`m` specialization (`1 ≤ m ≤ 4 * l`) at `r = (loopLen 3 (2 * l) : ℝ)` for angle
long-hop and exchange estimates (`m = 2`, `m = ρ ≤ l`, `m = 2 * l`, `m = 4 * l`). -/
theorem closeSum_loopLen_le {l m q : ℕ} (hm : 1 ≤ m) (hml : m ≤ 4 * l) (hL : 8 * l + 1 ≤ L)
    {R lip : ℝ} (hR : 0 < R) (hq : R ≤ (q : ℝ)) (hlip_q : lip ≤ 1804 / (q : ℝ))
    (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        if ∃ z ∈ Y, Body.Near m x z then sqn (FixedShift.family g ϕ Y x) else 0) ≤
      closeRadiusConst * ((m : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g +
          occupation .d3 (thicken .d3 (loopLen 3 (2 * l) : ℝ) A) g) := by
  have hLm : 2 * m + 1 ≤ L := by omega
  have hrm : 2 * (m : ℝ) ≤ (loopLen 3 (2 * l) : ℝ) := by
    have h1 : 2 * (m : ℝ) ≤ 8 * (l : ℝ) := by
      have : 2 * m ≤ 8 * l := by omega
      exact_mod_cast this
    exact h1.trans (eight_mul_le_loopLen l)
  exact closeSum_le hm hLm hR hq hrm hlip_q ϕ A hsupp hlip g

end SlidingBoxes

open Classical in
/-- Drop-in existential `TwoHoleBound`-style theorem for `FixedShift.family` across all
radii `m` and torus sizes `L`, ready for both marked-site and angle reductions. -/
theorem weighted_twoHoleBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (m : ℕ) {R q r lip : ℝ},
        1 ≤ m → C * (m : ℝ) ≤ (L : ℝ) →
        0 < R → R ≤ q → 2 * (m : ℝ) ≤ r → lip ≤ 1804 / q →
        ∀ (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L),
          (∀ x, ϕ x ≠ 0 → x ∈ A) →
          (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
          ∀ (g : TJConf (Sites .d3 L) → ℂ),
            (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
                if ∃ z ∈ Y, Body.Near m x z then sqn (FixedShift.family g ϕ Y x) else 0) ≤
              C * ((m : ℝ) / R) ^ 2 *
                (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) := by
  refine ⟨max closeRadiusConst 3, lt_max_of_lt_left closeRadiusConst_pos, ?_⟩
  intro L _ m R q r lip hm hCL hR hq hr hlip_q ϕ A hsupp hlip g
  have h3m : (3 : ℝ) * (m : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg m)).trans hCL
  have h3m_nat : 3 * m ≤ L := by exact_mod_cast h3m
  have hL : 2 * m + 1 ≤ L := by omega
  have h := closeSum_le hm hL hR hq hr hlip_q ϕ A hsupp hlip g
  unfold closeSum at h
  refine h.trans ?_
  have hK_nn : 0 ≤ weightedKinetic .d3 R ϕ g := weightedKinetic_nonneg R ϕ g
  have hO_nn : 0 ≤ occupation .d3 (thicken .d3 r A) g := by
    rw [← sum_siteOccupation_eq]
    exact Finset.sum_nonneg fun x _ => siteOccupation_nonneg x g
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (add_nonneg hK_nn hO_nn)

section DownstreamInterfaces

open MeasureTheory

open Classical in
/-- Pointwise decomposition of the two-offset spin exchange sum for `FixedShift.family`
into the hole-free loop exchange sum and `closeSum m g ϕ`, matching `exchange_sum`
in `HubbardTexture.Angle.Transport`. -/
theorem pairE_family_sum_le_loop_add_closeSum {L : ℕ} [NeZero L] (m : ℕ)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (u u' : Fin 3 → ℤ) (hu : ∀ j, |u j| ≤ m) (hu' : ∀ j, |u' j| ≤ m)
    (hu0 : (HubbardTexture.tor3 u : HubbardTexture.T3 L) ≠ 0)
    (hu0' : (HubbardTexture.tor3 u' : HubbardTexture.T3 L) ≠ 0) :
    (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
        HubbardDoping.Spin.pairE (x + HubbardTexture.tor3 u) (x + HubbardTexture.tor3 u')
          (FixedShift.family g ϕ Y x)) ≤
      (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
          if x + HubbardTexture.tor3 u ∉ insert x Y ∧
              x + HubbardTexture.tor3 u' ∉ insert x Y then
            HubbardDoping.Spin.pairE (x + HubbardTexture.tor3 u) (x + HubbardTexture.tor3 u')
              (FixedShift.family g ϕ Y x) else 0) +
        closeSum m g ϕ := by
  have hnear : ∀ (Y : Finset (HubbardTexture.T3 L)) (x : HubbardTexture.T3 L)
      (w : Fin 3 → ℤ), (∀ j, |w j| ≤ m) →
      (HubbardTexture.tor3 w : HubbardTexture.T3 L) ≠ 0 →
      x + HubbardTexture.tor3 w ∈ insert x Y →
      ∃ z ∈ Y, Body.Near m x z := by
    intro Y x w hw hw0 hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd (by simpa using h) hw0
    · exact ⟨_, h, w, hw, rfl⟩
  have hclose_eq : closeSum m g ϕ =
      ∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
        if ∃ z ∈ Y, Body.Near m x z then sqn (FixedShift.family g ϕ Y x) else 0 := rfl
  rw [hclose_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hc : x + HubbardTexture.tor3 u ∉ insert x Y ∧
      x + HubbardTexture.tor3 u' ∉ insert x Y
  · rw [ite_eq_left hc]
    refine le_add_of_nonneg_right ?_
    split_ifs
    · exact HubbardTexture.sqn_nonneg' _
    · exact le_rfl
  · have hz : ∃ z ∈ Y, Body.Near m x z := by
      rw [not_and_or, not_not, not_not] at hc
      exact hc.elim (hnear Y x u hu hu0) (hnear Y x u' hu' hu0')
    rw [ite_eq_right hc, ite_eq_left hz, zero_add]
    exact HubbardTexture.pairE_le_sqn _ _ _

open Classical in
/-- Two-offset spin exchange bound for `FixedShift.family` at radius `m`,
bounding the close-hole contribution by
`closeRadiusConst * (m / R) ^ 2 * (weightedKinetic + occupation)`
for the angle transport chain (`m = 2`, `m = ρ ≤ l`, `m = 2 * l`). -/
theorem pairE_family_sum_le {L : ℕ} [NeZero L] {m : ℕ} (hm : 1 ≤ m) (hL : 2 * m + 1 ≤ L)
    {R q r lip : ℝ} (hR : 0 < R) (hq : R ≤ q) (hr : 2 * (m : ℝ) ≤ r)
    (hlip_q : lip ≤ 1804 / q)
    (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ)
    (u u' : Fin 3 → ℤ) (hu : ∀ j, |u j| ≤ m) (hu' : ∀ j, |u' j| ≤ m)
    (hu0 : (HubbardTexture.tor3 u : HubbardTexture.T3 L) ≠ 0)
    (hu0' : (HubbardTexture.tor3 u' : HubbardTexture.T3 L) ≠ 0) :
    (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
        HubbardDoping.Spin.pairE (x + HubbardTexture.tor3 u) (x + HubbardTexture.tor3 u')
          (FixedShift.family g ϕ Y x)) ≤
      (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
          if x + HubbardTexture.tor3 u ∉ insert x Y ∧
              x + HubbardTexture.tor3 u' ∉ insert x Y then
            HubbardDoping.Spin.pairE (x + HubbardTexture.tor3 u) (x + HubbardTexture.tor3 u')
              (FixedShift.family g ϕ Y x) else 0) +
        closeRadiusConst * ((m : ℝ) / R) ^ 2 *
          (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) :=
  (pairE_family_sum_le_loop_add_closeSum m g ϕ u u' hu hu' hu0 hu0').trans
    (add_le_add le_rfl (closeSum_le hm hL hR hq hr hlip_q ϕ A hsupp hlip g))

open Classical in
/-- Dropped-bond marked-site integral bound for `FixedShift.family` at fixed shift `v`,
combining `HubbardDoping.Body.marked_site` with `weighted_close_hole_le`. -/
theorem droppedBond_family_sum_le :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ {L l : ℕ} [NeZero L] {R q r lip κ : ℝ},
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 →
        0 < R → R ≤ q → 8 * (l : ℝ) ≤ r → lip ≤ 1804 / q →
        ∀ (v : HubbardTexture.T3 L) (ϕ : Sites .d3 L → ℝ) (A : Region .d3 L),
          (∀ x, ϕ x ≠ 0 → x ∈ A) →
          (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
          ∀ (g : TJConf (Sites .d3 L) → ℂ),
            (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
              ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
                  droppedBond l v κ ω Y a (x - HubbardTexture.ee a) then
                ‖amplAt l v Y (FixedShift.family g ϕ Y) ω x‖ ^ 2 else 0)
                ∂allMeasure _ _) ≤
            closeWeightConst * ((l : ℝ) / R) ^ 2 *
                (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) +
              Cm / κ ^ 4 *
                ∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
                  ((∑ a, (sitePairs l Y x (x + HubbardTexture.ee a) (FixedShift.family g ϕ Y x) +
                      sitePairs l Y x (x - HubbardTexture.ee a) (FixedShift.family g ϕ Y x))) /
                    (l : ℝ) ^ 3 +
                    nearPairs l Y x (FixedShift.family g ϕ Y x) / (l : ℝ) ^ 6 +
                    sqn (FixedShift.family g ϕ Y x) / (l : ℝ) ^ 6) := by
  obtain ⟨Cm, hCm, hmark⟩ := marked_site 3 (by norm_num)
  refine ⟨Cm, hCm, ?_⟩
  intro L l _ R q r lip κ hl h16L hκ hκ1 hR hq hr hlip_q v ϕ A hsupp hlip g
  let R_term (Y : Finset (HubbardTexture.T3 L)) (x : HubbardTexture.T3 L) : ℝ :=
    (∑ a, (sitePairs l Y x (x + HubbardTexture.ee a) (FixedShift.family g ϕ Y x) +
        sitePairs l Y x (x - HubbardTexture.ee a) (FixedShift.family g ϕ Y x))) /
      (l : ℝ) ^ 3 +
      nearPairs l Y x (FixedShift.family g ϕ Y x) / (l : ℝ) ^ 6 +
      sqn (FixedShift.family g ϕ Y x) / (l : ℝ) ^ 6
  have hpoint : ∀ (Y : Finset (HubbardTexture.T3 L)) (x : HubbardTexture.T3 L),
      (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - HubbardTexture.ee a) then
        ‖amplAt l v Y (FixedShift.family g ϕ Y) ω x‖ ^ 2 else 0)
        ∂allMeasure _ _) ≤
      (if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) +
        Cm / κ ^ 4 * R_term Y x := fun Y x =>
    (hmark L l v κ Y (FixedShift.family g ϕ Y) x hl h16L hκ hκ1
      (FixedShift.family_valid g ϕ Y)).2
  have hsum :
      (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
        ∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
            droppedBond l v κ ω Y a (x - HubbardTexture.ee a) then
          ‖amplAt l v Y (FixedShift.family g ϕ Y) ω x‖ ^ 2 else 0)
          ∂allMeasure _ _) ≤
      closeSum (4 * l) g ϕ +
        Cm / κ ^ 4 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L, R_term Y x := by
    calc
      _ ≤ ∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
            ((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) +
              Cm / κ ^ 4 * R_term Y x) :=
          Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => hpoint Y x
      _ = (∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L,
            if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (FixedShift.family g ϕ Y x) else 0) +
          Cm / κ ^ 4 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L, R_term Y x := by
          refine ((Finset.sum_congr rfl fun Y _ => Finset.sum_add_distrib).trans
            Finset.sum_add_distrib).trans ?_
          exact congrArg (_ + ·)
            ((Finset.sum_congr rfl fun Y _ => (Finset.mul_sum _ _ _).symm).trans
              (Finset.mul_sum _ _ _).symm)
      _ = closeSum (4 * l) g ϕ +
          Cm / κ ^ 4 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x : HubbardTexture.T3 L, R_term Y x := rfl
  have hclose : closeSum (4 * l) g ϕ ≤
      closeWeightConst * ((l : ℝ) / R) ^ 2 *
        (weightedKinetic .d3 R ϕ g + occupation .d3 (thicken .d3 r A) g) :=
    weighted_close_hole_le (L := L) (by omega : 1 ≤ l) (by omega : 8 * l + 1 ≤ L)
      hR hq hr hlip_q ϕ A hsupp hlip g
  exact hsum.trans (add_le_add hclose le_rfl)

end DownstreamInterfaces

end WeakExchange.CloseWeight
