-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVHit
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude.BV

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
variable {d : Dim} {L q m l T : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}

lemma weighted_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ρ F : X → ℝ} (hi : Integrable ρ μ) (hn : ∀ x, 0 ≤ ρ x) (hm : Measurable F)
    {C : ℝ} (hC : ∀ x, F x ∈ Set.Icc 0 C) :
    Integrable (fun x => ρ x * F x) μ := by
  refine (hi.mul_const C).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hn x) (hC x).1)]
  exact mul_le_mul_of_nonneg_left (hC x).2 (hn x)

variable (M : SpinMeasurementSetup d L) (K : Cells d L R w) (η : ℝ)

/-- Complete smooth reading, before averaging the jittered partition. -/
def badCell (z : Sites d L) :=
  ∫ σ : M.FullLabel, M.fullWeight σ *
    (if (M.fullPair σ).badAt (M.fullOmega σ.1) R η (K.large z) then
      1 + (M.fullPair σ).localTrace (K.large z) else 0) ∂M.fullMeasure

def emptyCell (z : Sites d L) :=
  ∫ σ : M.FullLabel, M.fullWeight σ *
    (if (M.fullPair σ).emptyAt (M.fullOmega σ.1) R η (K.large z) then (1:ℝ) else 0)
    ∂M.fullMeasure

def badTotal (Y : Region d L) :=
  ∫ σ : M.FullLabel, M.fullWeight σ *
    K.rawBadCharge η (M.fullPair σ) (M.fullOmega σ.1) Y ∂M.fullMeasure

def emptyTotal (Y : Region d L) :=
  ∫ σ : M.FullLabel, M.fullWeight σ *
    K.rawEmptyVolume η (M.fullPair σ) (M.fullOmega σ.1) Y ∂M.fullMeasure

lemma bad_nn (z : Sites d L) : 0 ≤ badCell M K η z := by
  refine integral_nonneg fun σ => mul_nonneg (M.fullWeight_nonneg σ) ?_
  split
  · exact add_nonneg zero_le_one ((M.fullPair σ).localTrace_nonneg _)
  · exact le_rfl

lemma empty_nn (z : Sites d L) : 0 ≤ emptyCell M K η z := by
  refine integral_nonneg fun σ => mul_nonneg (M.fullWeight_nonneg σ) ?_
  split <;> positivity

lemma bad_sum (Y : Region d L) :
    ∑ z ∈ K.inside Y, badCell M K η z = badTotal M K η Y := by
  unfold badTotal Cells.rawBadCharge
  simp_rw [Finset.mul_sum]
  symm
  refine integral_finsetSum _ fun z _ => ?_
  refine weighted_integrable M.integral_fullWeight.1 M.fullWeight_nonneg
    (Measurable.ite (M.measurablePairFamily_full.measurableSet_badAt R η (K.large z))
      (measurable_const.add (M.measurablePairFamily_full.measurable_localTrace (K.large z)))
      measurable_const) (C := 1 + ((K.large z).card:ℝ)) fun σ => ?_
  split
  · exact ⟨add_nonneg zero_le_one ((M.fullPair σ).localTrace_nonneg _),
      by linarith only [(M.fullPair σ).localTrace_le_card (K.large z)]⟩
  · exact ⟨le_rfl,by positivity⟩

lemma empty_sum (hR : 0 < R) (hw : 0 ≤ w) (Y : Region d L) :
    w^d.toNat * (∑ z ∈ K.inside Y, emptyCell M K η z) ≤
      (8:ℝ)^d.toNat * emptyTotal M K η Y := by
  have hi (z : Sites d L) : Integrable (fun σ : M.FullLabel => M.fullWeight σ *
      (if (M.fullPair σ).emptyAt (M.fullOmega σ.1) R η (K.large z) then (1:ℝ) else 0))
      M.fullMeasure := by
    refine weighted_integrable M.integral_fullWeight.1 M.fullWeight_nonneg
      (Measurable.ite (M.measurablePairFamily_full.measurableSet_emptyAt R η (K.large z))
        measurable_const measurable_const) (C := 1) fun σ => ?_
    split <;> simp
  unfold emptyCell emptyTotal
  rw [← integral_finsetSum _ (fun z _ => hi z), ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ (fun z _ => hi z)).const_mul _)
    ((integrable_fullWeight_mul_rawEmptyVolume M hR K η Y).const_mul _) fun σ => ?_
  simp only [Cells.rawEmptyVolume, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · simpa only [mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (w_pow_le_eight_pow_mul_vol_box hR hw K z)
        (M.fullWeight_nonneg σ)
  · simp

end WeakExchange.SecondCrude.BV
