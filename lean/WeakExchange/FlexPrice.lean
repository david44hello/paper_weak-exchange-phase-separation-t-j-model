-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexErrorTotal
public import WeakExchange.FlexAnglePointwise
public import WeakExchange.FlexFlip
public import WeakExchange.FlexPotential
public import WeakExchange.TexturePrice
import all HubbardTexture.Angle.Main
import Mathlib

/-! # The rectangular spin potential with uniform constants -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture WeakExchange.Texture MeasureTheory Classical

set_option maxHeartbeats 1600000 in
theorem family_prop_A_2 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C' : ℝ), 0 < C' ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (G : Sections L),
      l₀ ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (G Y)) →
      ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, (if WeakB (2 * κ) l v Y ω a x then
          ‖amplAt l v Y (G Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
          ∂allMeasure _ _ ≤ κ * l * Texture.kinetic G + mass G / (l : ℝ) ^ 5 →
      ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (G Y) ω x‖ ^ 2 ∂allMeasure _ _ ≤
        (1 + C * δ) * ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (G Y) ω ∂allMeasure _ _ +
          C * δ * Texture.kinetic G + C' / (l : ℝ) ^ 5 * mass G := by
  obtain ⟨Cp, hCp, hpoint⟩ := texture_pointwise
  obtain ⟨Ce, hCe, herr⟩ := family_errAll_sum
  set K : ℝ := 2 + Cp + Ce + Cp * Ce with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, ?_⟩
  intro δ hδ hδK b hb
  have hδ2 : δ ≤ 1 / 2 := by
    refine hδK.le.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have : 0 < Cp * Ce := by positivity
    linarith
  have hδp : δ < 1 / Cp := by
    refine hδK.trans_le (one_div_le_one_div_of_le hCp ?_)
    have : 0 < Cp * Ce := by positivity
    linarith
  obtain ⟨κ₁, hκ₁, hpt⟩ := hpoint δ hδ hδp b hb
  have hd3 : 0 < δ ^ 3 := by positivity
  refine ⟨min κ₁ (δ ^ 3), lt_min hκ₁ hd3, ?_⟩
  intro κ hκ hκ0
  obtain ⟨l₁, hl₁⟩ := hpt κ hκ (hκ0.trans (min_le_left _ _))
  refine ⟨l₁ + 5 + ⌈1 / δ ^ 3⌉₊ + ⌈1 / κ⌉₊ + 8 * b, Cp / δ * (Ce / δ ^ 3), by positivity, ?_⟩
  intro _ L _ l v G hl hL valid hW
  have hk := kinetic_nonneg G
  have hh := mass_nonneg G
  have hl5 : 5 ≤ l := by omega
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl5
  have hKC : Cp * l ≤ L ∧ Ce * l ≤ L ∧ (2 : ℝ) * l ≤ L := by
    have h0 : 0 < Cp * Ce := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> refine (mul_le_mul_of_nonneg_right ?_ (by linarith)).trans hL <;> linarith
  have hl1 : 1 ≤ δ ^ 3 * l := by
    have h1 : 1 / δ ^ 3 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / δ ^ 3⌉₊ ≤ l))
    rw [div_le_iff₀ hd3] at h1
    linarith
  have hκl : 1 ≤ κ * l := by
    have h1 : 1 / κ ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / κ⌉₊ ≤ l))
    rw [div_le_iff₀ hκ] at h1
    linarith
  set M : ℕ := ⌈δ ^ 3 * l⌉₊ with hMdef
  have hM : δ ^ 3 * l ≤ M := Nat.le_ceil _
  have hM' : (M : ℝ) ≤ 2 * δ ^ 3 * l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ ^ 3 * (l : ℝ) by positivity)).le
    linarith
  have hg := valid
  have hLb : 8 * b + 4 ≤ L := by
    have h1 : 2 * l ≤ L := by exact_mod_cast hKC.2.2
    omega
  have valid : ∀ Y, Integrable (fun ω => gradM b l v Y (G Y) ω) (allMeasure _ _) := fun Y =>
    (prop_4_4 b l hb (by omega) hLb v Y (G Y) (hg Y) 0 le_rfl zero_le_one).2.2.1
  obtain ⟨hE, hEs⟩ := herr δ κ L l M v G hδ hδ2 hκ (hκ0.trans (min_le_right _ _)) hl5 hKC.2.1 hl1 hκl hM hM' hg
    (by simpa only [errWeak] using hW)
  have hone : ∀ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (G Y) ω x‖ ^ 2 ∂allMeasure _ _ ≤
      (1 + Cp * δ) * ∫ ω, gradM b l v Y (G Y) ω ∂allMeasure _ _ +
        Cp / δ * ∫ ω, errAll δ κ l M v Y (G Y) ω ∂allMeasure _ _ := by
    intro Y
    have hi := fun a x => integrable_potV κ l v Y (G Y) (hg Y) a x
    have e1 : ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (G Y) ω x‖ ^ 2 ∂allMeasure _ _ =
        ∫ ω, ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y (G Y) ω x‖ ^ 2 ∂allMeasure _ _ := by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => hi a x]
      exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun x _ => hi a x).symm
    rw [e1, ← integral_const_mul, ← integral_const_mul, ← integral_add ((valid Y).const_mul _) ((hE Y).const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => hi a x)
      (((valid Y).const_mul _).add ((hE Y).const_mul _)) fun ω => ?_
    exact hl₁ L l M v Y (G Y) ω (by omega) hKC.1 (hg Y) hM hM'
  refine (Finset.sum_le_sum fun Y _ => hone Y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hGn : 0 ≤ ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (G Y) ω ∂allMeasure _ _ :=
    Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => by
      unfold gradM
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
  have h1 : (1 + Cp * δ) * ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (G Y) ω ∂allMeasure _ _ ≤
      (1 + K * δ) * ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (G Y) ω ∂allMeasure _ _ := by
    refine mul_le_mul_of_nonneg_right ?_ hGn
    have : Cp * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by have : 0 < Cp * Ce := by positivity
                                                            linarith) hδ.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left hEs (show 0 ≤ Cp / δ by positivity)
  have h3 : Cp / δ * (Ce * δ ^ 2 * Texture.kinetic G + Ce / δ ^ 3 * (mass G / (l : ℝ) ^ 5)) =
      Cp * Ce * (δ * Texture.kinetic G) + Cp / δ * (Ce / δ ^ 3) / (l : ℝ) ^ 5 * mass G := by
    field_simp
  have h4 : Cp * Ce * (δ * Texture.kinetic G) ≤ K * δ * Texture.kinetic G := by
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end WeakExchange.Flex
