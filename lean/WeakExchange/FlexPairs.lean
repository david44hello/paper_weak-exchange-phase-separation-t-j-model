-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMean
public import WeakExchange.TexturePairs
import all WeakExchange.FlexMean
import all HubbardTexture.Angle.Mean
import Mathlib

/-! # Averages of pairs, dipoles and cell means -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture WeakExchange.Texture MeasureTheory Classical

theorem family_pair_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (v : T3 L)
    (G : Sections L), 1 ≤ ρ → C * ρ ≤ L → (∀ Y, IsHoleFamily Y (G Y)) →
    (∀ Y, Integrable (fun ω => errPair ρ l v Y (G Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errPair ρ l v Y (G Y) ω ∂allMeasure _ _ ≤ C * (ρ : ℝ) ^ 5 * Texture.kinetic G := by
  obtain ⟨C, hC, H⟩ := family_long_hop
  refine ⟨27 * C, by positivity, ?_⟩
  intro _ L _ l ρ v G hρ hL hG
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hK := kinetic_nonneg G
  have h := fun Y => integral_errPair_le ρ l v Y (G Y) (hG Y)
  refine ⟨fun Y => (h Y).1, ?_⟩
  calc _ ≤ ∑ Y : Finset (T3 L), ∑ u ∈ offBox ρ, ∑ x, sqn (longHop (G Y) x (x + tor3 u)) :=
        Finset.sum_le_sum fun Y _ => (h Y).2
    _ = ∑ u ∈ offBox ρ, ∑ Y : Finset (T3 L), ∑ x, sqn (longHop (G Y) x (x + tor3 u)) := Finset.sum_comm
    _ ≤ ∑ u ∈ offBox ρ, C * (ρ : ℝ) ^ 2 * Texture.kinetic G :=
        Finset.sum_le_sum fun u hu => H L ρ G u hρ (by nlinarith) (mem_offBox.mp hu)
    _ = (2 * (ρ : ℝ) + 1) ^ 3 * (C * (ρ : ℝ) ^ 2 * Texture.kinetic G) := by
        rw [Finset.sum_const, card_offBox, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (3 * (ρ : ℝ)) ^ 3 * (C * (ρ : ℝ) ^ 2 * Texture.kinetic G) := by
        gcongr
        linarith
    _ = _ := by ring

theorem family_dip_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L)
    (G : Sections L) (a : Fin 3), C ≤ L → (∀ Y, IsHoleFamily Y (G Y)) →
    (∀ Y, Integrable (fun ω => errDip l v Y (G Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errDip l v Y (G Y) a ω ∂allMeasure _ _ ≤ C * Texture.kinetic G := by
  obtain ⟨C, hC, H⟩ := family_long_hop
  refine ⟨4 * C + 4, by positivity, ?_⟩
  intro _ L _ l v G a hL hG
  have hK := kinetic_nonneg G
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have h := fun Y => integral_errDip_le (by omega) l v Y (G Y) a (hG Y)
  refine ⟨fun Y => (h Y).1, (Finset.sum_le_sum fun Y _ => (h Y).2).trans ?_⟩
  have h2 := H L 2 G (Pi.single a 2) (by norm_num) (by push_cast; linarith)
    (fun j => by by_cases hj : j = a <;> simp [hj])
  refine h2.trans ?_
  push_cast
  nlinarith

theorem family_mean_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l ρ : ℕ) (v : T3 L)
    (κ : ℝ) (G : Sections L) (a : Fin 3), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    1 ≤ κ * l → 1 ≤ ρ → ρ ≤ l → 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3 → (∀ Y, IsHoleFamily Y (G Y)) →
    (∀ Y, Integrable (fun ω => errMean κ l v Y (G Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errMean κ l v Y (G Y) a ω ∂allMeasure _ _ ≤
      C * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 3 + κ ^ 2 * (l : ℝ) ^ 7 / (ρ : ℝ) ^ 3) * Texture.kinetic G := by
  classical
  obtain ⟨D, hD, hpair⟩ := family_pair_sum
  let C : ℝ := 512 * (D + 1)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hC2 : (2 : ℝ) ≤ C := by
    dsimp [C]
    linarith
  have hCD : D ≤ C := by
    dsimp [C]
    linarith
  have hC2D : 2 * D ≤ C := by
    dsimp [C]
    linarith
  have hC32 : 32 * D ≤ C := by
    dsimp [C]
    linarith
  have hC256 : 256 * D ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro _ L instL l ρ v κ G a hl hCL hκ hκquarter hκl hρ hρl hsmall hG
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by
    have hρone : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hρl_real : (ρ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hρl
  have hL_real : (2 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hC2 hl0).trans hCL
  have hL : 2 * l ≤ L := by exact_mod_cast hL_real
  have hρL : D * (ρ : ℝ) ≤ (L : ℝ) := by
    calc
      D * (ρ : ℝ) ≤ D * (l : ℝ) :=
        mul_le_mul_of_nonneg_left hρl_real hD.le
      _ ≤ C * (l : ℝ) := mul_le_mul_of_nonneg_right hCD hl0
      _ ≤ (L : ℝ) := hCL
  have h2lL : D * ((2 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    calc
      D * ((2 * l : ℕ) : ℝ) = (2 * D) * (l : ℝ) := by
        push_cast
        ring
      _ ≤ C * (l : ℝ) := mul_le_mul_of_nonneg_right hC2D hl0
      _ ≤ (L : ℝ) := hCL
  have hpρ := hpair L l ρ v G hρ hρL hG
  have hp2l := hpair L l (2 * l) v G (by omega) h2lL hG
  have hlocal (Y : Finset (T3 L)) :=
    mean_integral_le_pairs κ l ρ v Y (G Y) a
      hl hL hκl hρ hρl hsmall (hpρ.1 Y) (hp2l.1 Y)
  have hpair_nonneg :
      0 ≤ ∑ Y : Finset (T3 L),
        ∫ ω, errPair ρ l v Y (G Y) ω ∂allMeasure _ _ := by
    apply Finset.sum_nonneg
    intro Y _
    exact integral_nonneg fun ω =>
      mean_errPair_nonneg ρ l v Y (G Y) ω
  have hK : 0 ≤ Texture.kinetic G := by
    have hprod : 0 ≤ D * (ρ : ℝ) ^ 5 * Texture.kinetic G :=
      hpair_nonneg.trans hpρ.2
    have hcoef : 0 < D * (ρ : ℝ) ^ 5 :=
      mul_pos hD (pow_pos hρpos 5)
    by_contra hn
    have hneg : D * (ρ : ℝ) ^ 5 * Texture.kinetic G < 0 :=
      mul_neg_of_pos_of_neg hcoef (lt_of_not_ge hn)
    linarith
  refine ⟨fun Y => (hlocal Y).1, ?_⟩
  let A : ℝ := 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3
  let B : ℝ := 8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  calc
    (∑ Y : Finset (T3 L),
        ∫ ω, errMean κ l v Y (G Y) a ω ∂allMeasure _ _) ≤
        ∑ Y : Finset (T3 L),
          (A * (∫ ω, errPair ρ l v Y (G Y) ω ∂allMeasure _ _) +
            B * (∫ ω, errPair (2 * l) l v Y (G Y) ω ∂allMeasure _ _)) := by
      apply Finset.sum_le_sum
      intro Y _
      exact (hlocal Y).2
    _ = A * (∑ Y : Finset (T3 L),
          ∫ ω, errPair ρ l v Y (G Y) ω ∂allMeasure _ _) +
        B * (∑ Y : Finset (T3 L),
          ∫ ω, errPair (2 * l) l v Y (G Y) ω ∂allMeasure _ _) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A * (D * (ρ : ℝ) ^ 5 * Texture.kinetic G) +
        B * (D * ((2 * l : ℕ) : ℝ) ^ 5 * Texture.kinetic G) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hpρ.2 hA)
        (mul_le_mul_of_nonneg_left hp2l.2 hB)
    _ ≤ C * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 3 +
        κ ^ 2 * (l : ℝ) ^ 7 / (ρ : ℝ) ^ 3) * Texture.kinetic G := by
      simpa only [A, B, Nat.cast_mul, Nat.cast_ofNat] using
        (mean_pair_arithmetic D C κ (l : ℝ) (ρ : ℝ) (Texture.kinetic G)
          hl0 hρpos hK hC32 hC256)

end WeakExchange.Flex
