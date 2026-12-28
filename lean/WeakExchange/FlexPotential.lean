-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexHop
public import HubbardTexture.Angle.Main
import all HubbardTexture.Angle.Main
import Mathlib

/-! # Integrating the rectangular wall potential -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable [Mesh]

private lemma main_measurable_weakWall {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (I I' : T3 L) :
    MeasurableSet {ω : T3 L → Label (T3 L) | WeakWall κ l v Y ω I I'} := by
  have h1 := measurable_flips (L := L) fun B => (∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ I') ∧
    ((B I).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧ ((B I').card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2
  have h2 : MeasurableSet {ω : T3 L → Label (T3 L) | cellAngle ω I I' ≤ κ ^ 2} :=
    measurableSet_le (measurable_cellAngle I I') measurable_const
  convert h1.inter h2 using 1
  ext ω
  simp only [WeakWall, Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- The potential times the square of an amplitude is integrable. -/
lemma integrable_potV {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 3) (x : T3 L) :
    Integrable (fun ω => potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure _ _) := by
  set I := wallL l v a x
  set I' := nxtCell l I a
  set q : ℝ := (gapLen l I a : ℝ) ^ 2
  have hq : 0 ≤ q := by positivity
  have hm : Measurable fun ω => potV κ l v Y ω a x := by
    unfold potV
    exact Measurable.ite (main_measurable_weakWall κ l v Y I I') ((measurable_cellAngle I I').div_const _) measurable_const
  refine ((integrable_amplAt l v Y g hg x).1.const_mul (1 / q)).mono'
    (hm.mul ((measurable_amplAt l v Y g x).norm.pow_const 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hA := cellAngle_mem ω I I'
  have hp : 0 ≤ potV κ l v Y ω a x ∧ potV κ l v Y ω a x ≤ 1 / q := by
    unfold potV
    split_ifs
    · exact ⟨div_nonneg hA.1 hq, div_le_div_of_nonneg_right hA.2 hq⟩
    · exact ⟨le_rfl, by positivity⟩
  rw [Real.norm_of_nonneg (mul_nonneg hp.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hp.2 (sq_nonneg _)

end WeakExchange.Flex
