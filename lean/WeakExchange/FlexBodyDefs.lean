-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardTexture/Body/{Pot,FlipStep,OneBody} and Flip/Isolate for translated rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexCoord
public import WeakExchange.FlexDefs
public import HubbardTexture.Body.Pot
import Mathlib

/-! # Directions, isolated flips and the one-hole bracket -/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open scoped ComplexConjugate
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable [Mesh]

variable {L : ℕ} [NeZero L]

/-- The complex conjugate of the direction of the cell of `x`. -/
def cbar (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (x : T3 L) (i : Fin 2) : ℂ :=
  conj (dirVec (ω (cellIdx l v x)).1 i)

omit [NeZero L] in
theorem cbar_unit (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (x : T3 L) : ip (cbar l v ω x) (cbar l v ω x) = 1 := by
  have h := dirVec_unit (ω (cellIdx l v x)).1
  simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def] at h
  simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, cbar, Complex.conj_conj]
  rw [← h]
  ring

omit [NeZero L] in
theorem bondPhase_unit (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) :
    ‖bondPhase l v ω a x‖ = 1 := by
  unfold bondPhase
  split_ifs with h
  · simp
  · unfold wallPhase
    split_ifs with h'
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h')]

theorem potV_nonneg (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) :
    0 ≤ potV κ l v Y ω a x := by
  unfold potV
  split_ifs
  · exact div_nonneg (cellAngle_nonneg _ _ _) (sq_nonneg _)
  · exact le_rfl

theorem potV_le (κ : ℝ) (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3)
    (x : T3 L) : potV κ l v Y ω a x ≤ κ ^ 2 / (l : ℝ) ^ 2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hI : (wallL l v a x a).val < num l L := by
    unfold wallL
    split_ifs
    · exact cellIdx_val_lt l hl hL v x a
    · exact (nxt_prv_val_lt l hl hL _ a (cellIdx_val_lt l hl hL v x a)).2
  have hg : (l : ℝ) ≤ gapLen l (wallL l v a x) a := by exact_mod_cast gapLen_ge l hl hL _ a hI
  unfold potV
  split_ifs with h
  · exact div_le_div₀ (sq_nonneg _) h.2.2.2 (by positivity) (pow_le_pow_left₀ hl0.le hg 2)
  · positivity

omit [NeZero L] in
/-- On one cell the potential depends only on the coordinate in the direction `a`. -/
theorem potV_layer (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x x' : T3 L)
    (h : cellIdx l v x = cellIdx l v x') (ha : x a = x' a) : potV κ l v Y ω a x = potV κ l v Y ω a x' := by
  have h1 : cellPos l v a x = cellPos l v a x' := by unfold cellPos; rw [h, ha]
  have h2 : wallL l v a x = wallL l v a x' := by
    unfold wallL Behind
    rw [h, h1]
  unfold potV
  rw [h2]

open Classical in
/-- The energy on the free bonds and on the bonds at the isolated flipped sites. -/
def freeStarE (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
    (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then ‖β (x + ee a) - β x‖ ^ 2 else 0

/-- The dropped bonds without the bonds at isolated flipped sites. -/
def DropS (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : Prop :=
  DropB κ l v Y ω a x ∧ ¬(Flipped l v ω x ∧ Isolated b l v Y ω x) ∧
    ¬(Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))

/-- The function `M` differs from `β` only near isolated flipped sites. -/
def NearFlips (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β M : T3 L → ℂ) : Prop :=
  ∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x

theorem freeE_nonneg (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : 0 ≤ freeE l v ω β :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

open Classical in
/-- The bracket of equation (A.8) for one label and one `Y`. -/
def bracket {L : ℕ} [NeZero L] (b : ℕ) (κ δ w β₁ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) : ℝ :=
  freeE l v ω β - (1 - δ) * kap0 * dipE b l v Y ω β +
    w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
    β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
    alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2

end WeakExchange.Flex
