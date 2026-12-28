-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexWeight
public import WeakExchange.TextureWeight
import all WeakExchange.FlexWeight
import all WeakExchange.TextureWeight
import Mathlib

/-! # Summing the rectangular flipped-site weights -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture WeakExchange.Texture MeasureTheory Classical

theorem family_weight_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L)
    (κ : ℝ) (G : Sections L), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    (∀ Y, IsHoleFamily Y (G Y)) →
    (∀ Y, Integrable (fun ω => errWeight κ l v Y (G Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errWeight κ l v Y (G Y) ω ∂allMeasure _ _ ≤
      C * (l : ℝ) ^ 5 * Texture.kinetic G := by
  let C := 24 * (531441 * FixedWeak.wallPairConst)
  have hc : 16 ≤ C := by norm_num [C, FixedWeak.wallPairConst]
  refine ⟨C,by linarith,?_⟩
  intro _ L _ l v κ G hl hL hκ hκ1 hG
  have hl0 : (0 : ℝ) < l := by positivity
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := (mul_le_mul_of_nonneg_right hc hl0.le).trans hL
    exact_mod_cast this
  have h := fun Y => weight_fixed l hl hL16 v κ hκ hκ1 Y (G Y) (hG Y)
  refine ⟨fun Y => (h Y).1, ?_⟩
  unfold Texture.kinetic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => (h Y).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (near_all hl hL16 Y (G Y)) (by positivity)).trans_eq ?_
  unfold C
  field_simp
  ring

end WeakExchange.Flex
