-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange/Outside.lean for translated rectangular meshes and general bond costs.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexCells
public import WeakExchange.Outside
import Mathlib

/-! # Exchange and hopping costs on the walls of a translated rectangular mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Outside (unifSiteLaw dim_toReal_eq_nat weightedOrdCost weightedOrdCost_nonneg weightedKinetic)

variable [Mesh] {d : Dim} {L : ℕ} [NeZero L]

/-- Under `unifSiteLaw d L`, any nearest-neighbor bond `(x, y)` is a cell-wall bond with
probability at most `1 / l` whenever `1 ≤ l` and `2 * l ≤ L`. -/
lemma bondWallProb_le {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L)
    {x y : Sites d L} (hadj : (torusGraph d.toNat L).Adj x y) :
    (unifSiteLaw d L).mean (fun v => if cellIdx l v x ≠ cellIdx l v y then (1 : ℝ) else 0) ≤
      1 / (l : ℝ) := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hN_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by unfold torusSites; push_cast; rfl
  have hN : 0 < (torusSites d L : ℝ) := by rw [hN_eq]; positivity
  have hmean_eq :
      (unifSiteLaw d L).mean (fun v => if cellIdx l v x ≠ cellIdx l v y then (1 : ℝ) else 0) =
      (1 / (torusSites d L : ℝ)) *
        ((Finset.univ.filter fun v : Sites d L => cellIdx l v x ≠ cellIdx l v y).card : ℝ) := by
    unfold Law.mean unifSiteLaw
    dsimp only
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hmean_eq]
  obtain ⟨_, a, rfl | rfl⟩ := hadj
  · have hwf := wall_fraction (d := d.toNat) (L := L) l hl h2lL x a
    calc
      (1 / (torusSites d L : ℝ)) *
          ((Finset.univ.filter fun v : Sites d L =>
            cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ)
        ≤ (1 / (torusSites d L : ℝ)) * ((L : ℝ) ^ d.toNat / (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hwf (by positivity)
      _ = 1 / (l : ℝ) := by rw [hN_eq]; field_simp [hN.ne']
  · have hsym : (Finset.univ.filter fun v : Sites d L =>
        cellIdx l v (y + Pi.single a 1) ≠ cellIdx l v y) =
      Finset.univ.filter fun v : Sites d L =>
        cellIdx l v y ≠ cellIdx l v (y + Pi.single a 1) := by
      ext v; simp [ne_comm]
    rw [hsym]
    have hwf := wall_fraction (d := d.toNat) (L := L) l hl h2lL y a
    calc
      (1 / (torusSites d L : ℝ)) *
          ((Finset.univ.filter fun v : Sites d L =>
            cellIdx l v y ≠ cellIdx l v (y + Pi.single a 1)).card : ℝ)
        ≤ (1 / (torusSites d L : ℝ)) * ((L : ℝ) ^ d.toNat / (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hwf (by positivity)
      _ = 1 / (l : ℝ) := by rw [hN_eq]; field_simp [hN.ne']

/-- Oriented nearest-neighbor wall bonds whose initial site belongs to `Z`. -/
def wallBondsFrom (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L) (Z : Region d L) :
    Finset (Sites d L × Sites d L) :=
  (Z ×ˢ Finset.univ).filter fun e =>
    (torusGraph d.toNat L).Adj e.1 e.2 ∧ cellIdx l v e.1 ≠ cellIdx l v e.2

lemma mean_wallBondsFrom_card_le {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (Z : Region d L) :
    (unifSiteLaw d L).mean (fun v => ((wallBondsFrom d L l v Z).card : ℝ)) ≤
      (2 * d.toReal / (l : ℝ)) * (Z.card : ℝ) := by
  let E_Z : Finset (Sites d L × Sites d L) :=
    (Z ×ˢ Finset.univ).filter fun e => (torusGraph d.toNat L).Adj e.1 e.2
  have hcard_eq : ∀ v : Sites d L, ((wallBondsFrom d L l v Z).card : ℝ) =
      ∑ e ∈ E_Z, if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0 := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [wallBondsFrom, E_Z, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true]
    tauto
  simp_rw [hcard_eq]
  rw [(unifSiteLaw d L).mean_sum E_Z]
  have hEZ_le : (E_Z.card : ℝ) ≤ 2 * d.toReal * (Z.card : ℝ) := by
    have hnat : E_Z.card ≤ Z.card * (2 * d.toNat) := by
      have heq : E_Z.card = ∑ x ∈ Z,
          (Finset.univ.filter fun y : Sites d L => (torusGraph d.toNat L).Adj x y).card := by
        dsimp only [E_Z]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
      rw [heq]
      calc
        ∑ x ∈ Z, (Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card
          ≤ ∑ _x ∈ Z, 2 * d.toNat := Finset.sum_le_sum fun x _ => torus_degLe d.toNat L x
        _ = Z.card * (2 * d.toNat) := by rw [Finset.sum_const, smul_eq_mul]
    rw [dim_toReal_eq_nat]
    have hr : (E_Z.card : ℝ) ≤ (Z.card : ℝ) * (2 * (d.toNat : ℝ)) := by exact_mod_cast hnat
    linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  calc
    ∑ e ∈ E_Z, (unifSiteLaw d L).mean
        (fun v => if cellIdx l v e.1 ≠ cellIdx l v e.2 then (1 : ℝ) else 0)
      ≤ ∑ _e ∈ E_Z, (1 / (l : ℝ)) :=
        Finset.sum_le_sum fun e he => bondWallProb_le hl h2lL (Finset.mem_filter.mp he).2
    _ = (E_Z.card : ℝ) * (1 / (l : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * d.toReal * (Z.card : ℝ)) * (1 / (l : ℝ)) :=
        mul_le_mul_of_nonneg_right hEZ_le (by positivity)
    _ = (2 * d.toReal / (l : ℝ)) * (Z.card : ℝ) := by ring

/-- Rescaled cutoff-weighted hopping cost restricted to cell-wall bonds of partition shift `v`. -/
def weightedWallKinetic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (v : Sites d L) (R : ℝ) (ϕ : Sites d L → ℝ)
    (g : TJConf (Sites d L) → H) : ℝ :=
  R ^ 2 * ∑ e ∈ (bonds d L Finset.univ).filter (fun e => cellIdx l v e.1 ≠ cellIdx l v e.2),
    weightedOrdCost (stdSign _) ϕ e.1 e.2 g

lemma weightedWallKinetic_nonneg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (l : ℕ) (v : Sites d L) (R : ℝ) (ϕ : Sites d L → ℝ) (g : TJConf (Sites d L) → H) :
    0 ≤ weightedWallKinetic d l v R ϕ g :=
  mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..)

/-- The translation gain applies to every nonnegative majorant independent of
the mesh shift, including bounds summed over shift-dependent readings. -/
lemma mean_wall_sum_le {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L)
    (F : Sites d L × Sites d L → ℝ) (hF : ∀ e, 0 ≤ F e) :
    (unifSiteLaw d L).mean (fun v =>
      ∑ e ∈ (bonds d L Finset.univ).filter (fun e => cellIdx l v e.1 ≠ cellIdx l v e.2),
        F e) ≤ (1 / (l : ℝ)) * ∑ e ∈ bonds d L Finset.univ, F e := by
  simp_rw [Finset.sum_filter, (unifSiteLaw d L).mean_sum (bonds d L Finset.univ)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h := mul_le_mul_of_nonneg_left (bondWallProb_le hl h2lL
    (d := d) (x := e.1) (y := e.2) (Finset.mem_filter.mp he).2) (hF e)
  rw [← Law.mean_scale, mul_comm (F e) (1 / (l : ℝ))] at h
  simpa only [mul_ite, mul_one, mul_zero] using h

/-- Averaging over the mesh translations gains a factor of `1 / l`. -/
theorem mean_weightedWallKinetic_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : ℕ} (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (R : ℝ) (ϕ : Sites d L → ℝ)
    (g : TJConf (Sites d L) → H) :
    (unifSiteLaw d L).mean (fun v => weightedWallKinetic d l v R ϕ g) ≤
      (1 / (l : ℝ)) * weightedKinetic d R ϕ g := by
  unfold weightedWallKinetic weightedKinetic
  rw [Law.mean_scale, mul_left_comm (1 / (l : ℝ)) (R ^ 2)]
  exact mul_le_mul_of_nonneg_left (mean_wall_sum_le hl h2lL
    (fun e => weightedOrdCost (stdSign _) ϕ e.1 e.2 g)
    (fun _ => weightedOrdCost_nonneg ..)) (sq_nonneg R)

end WeakExchange.Flex
