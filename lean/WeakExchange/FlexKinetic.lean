-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.OutsideCut
public import WeakExchange.SpinRead
import WeakExchange.Crude
import Mathlib

/-! # Weighted hopping after smooth exchange readings -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Outside (weightedOrdCost weightedKinetic weightedOccupation siteOccupation)
open Reading (ReadOutcome readWave readBondConst)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {d : Dim} {L l N : ℕ} [NeZero L] {τ δ : ℝ}

/-- A single ordered bond can use a multiplier depending only on the set of holes.
On the double-vacancy term the initial endpoint still receives its own weight. -/
lemma weightedOrdCost_eq_labelState {V : Type} [Fintype V] [DecidableEq V]
    (sg : SignRule V) (ϕ : V → ℝ) (x y : V) (f : TJConf V → H) :
    weightedOrdCost sg ϕ x y f =
      ordCost sg x y (labelState f (fun X => if x ∈ X then ϕ x else ϕ y)) := by
  unfold weightedOrdCost ordCost labelState weigh
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · have hs : swapAt x y η x = η y := by simp [swapAt]
    by_cases hy : η y = none
    · simp [hx, hy, norm_smul, mul_pow, sq_abs]
    · simp [hx, hy, hs, smul_smul, mul_comm (ϕ x)]
  · simp [hx]

/-- The right side of the ordered-bond bound is independent of the read family. -/
def readBondBound (d : Dim) {L : ℕ} [NeZero L] (l : ℕ) (δ τ : ℝ)
    (sg : SignRule (Sites d L)) (ϕ : Sites d L → ℝ) (x y : Sites d L)
    (f : TJConf (Sites d L) → H) : ℝ :=
  (1 + δ) * weightedOrdCost sg ϕ x y f +
    readBondConst d δ τ / ((l : ℝ) ^ (2 * d.toNat)) * (ϕ x ^ 2 * siteOccupation x f)

lemma readBondBound_nonneg (l : ℕ) (hδ : 0 < δ) (τ : ℝ)
    (sg : SignRule (Sites d L)) (ϕ : Sites d L → ℝ) (x y : Sites d L)
    (f : TJConf (Sites d L) → H) :
    0 ≤ readBondBound d l δ τ sg ϕ x y f :=
  add_nonneg (mul_nonneg (by positivity) (Outside.weightedOrdCost_nonneg ..))
    (mul_nonneg (div_nonneg (Reading.readBondConst_nonneg d hδ τ) (by positivity))
      (mul_nonneg (sq_nonneg _) (Outside.siteOccupation_nonneg ..)))

/-- Lemma 8.2 for a spatially weighted ordered bond, with the original constant. -/
theorem sum_readWave_weightedOrdCost_le (hτ : 0 < τ) (hδ : 0 < δ)
    {P : Finset (Region d L)} (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hl : 1 ≤ l) (hcard : ∀ D ∈ P, l ^ d.toNat ≤ D.card)
    (sg : SignRule (Sites d L)) (ϕ : Sites d L → ℝ) (x y : Sites d L)
    (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ P, weightedOrdCost sg ϕ x y (readWave d τ P s f) ≤
      readBondBound d l δ τ sg ϕ x y f := by
  let θ : Region d L → ℝ := fun X => if x ∈ X then ϕ x else ϕ y
  have h := Reading.lemma_8_2_ordCost_le d hτ hδ hP hl hcard sg x y (labelState f θ)
  have he : siteOccupation x (labelState f θ) = ϕ x ^ 2 * siteOccupation x f := by
    unfold siteOccupation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hx : η x = none <;>
      simp [labelState, weigh, θ, hx, norm_smul, mul_pow, sq_abs]
  unfold readBondBound
  simp_rw [weightedOrdCost_eq_labelState, ← Reading.readWave_labelState]
  rw [← he]
  exact h

/-- Summing the common majorant costs only the maximum degree times the
weighted occupation, for either the ordinary or the wall calculation. -/
lemma sum_readBondBound_le (hδ : 0 < δ) (l : ℕ) (R τ : ℝ)
    (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    R ^ 2 * ∑ e ∈ bonds d L Finset.univ, readBondBound d l δ τ (stdSign _) ϕ e.1 e.2 f ≤
      (1 + δ) * weightedKinetic d R ϕ f +
        (2 * d.toReal) * readBondConst d δ τ * (R ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
          weightedOccupation ϕ f := by
  have ho := Crude.sum_bonds_fst_le (d := d) (L := L) Finset.univ
    (g := fun x => ϕ x ^ 2 * siteOccupation x f)
    (fun x _ => mul_nonneg (sq_nonneg _) (Outside.siteOccupation_nonneg x f))
  have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
  have hc := div_nonneg (Reading.readBondConst_nonneg d hδ τ)
    (by positivity : 0 ≤ (l : ℝ) ^ (2 * d.toNat))
  unfold readBondBound weightedKinetic weightedOccupation
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ho hc)) (sq_nonneg R)).trans_eq ?_
  ring

/-- The smooth reading estimate on the full weighted kinetic energy. -/
theorem sum_readWave_weightedKinetic_le_const (hτ : 0 < τ) (hδ : 0 < δ)
    {P : Finset (Region d L)} (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hl : 1 ≤ l) (hcard : ∀ D ∈ P, l ^ d.toNat ≤ D.card)
    (R : ℝ) (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ P, weightedKinetic d R ϕ (readWave d τ P s f) ≤
      (1 + δ) * weightedKinetic d R ϕ f +
        (2 * d.toReal) * readBondConst d δ τ * (R ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
          weightedOccupation ϕ f := by
  refine le_trans ?_ (sum_readBondBound_le hδ l R τ ϕ f)
  unfold weightedKinetic
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
    sum_readWave_weightedOrdCost_le hτ hδ hP hl hcard (stdSign _) ϕ e.1 e.2 f) (sq_nonneg R)

omit [InnerProductSpace ℝ H] in
/-- Use the numerical allowance in the exterior reduction once the resolution
is large enough. The smooth reading itself does not depend on `N`. -/
lemma read_error_le (hN : readBondConst d δ τ ≤ (1 + 1 / δ) * 32 * (N : ℝ) ^ 2)
    (l : ℕ) (R : ℝ) (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    (2 * d.toReal) * readBondConst d δ τ * (R ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
        weightedOccupation ϕ f ≤
      (1 + 1 / δ) * (64 * d.toReal) *
        (R ^ 2 * (N : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) * weightedOccupation ϕ f := by
  have hd := Sec1.dim_toReal_pos d
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2 * d.toReal))
    (by positivity : 0 ≤ R ^ 2 / (l : ℝ) ^ (2 * d.toNat)))
    (Outside.weightedOccupation_nonneg ϕ f)).trans_eq ?_
  ring

/-- Weighted kinetic bound in the normalization of Section 4. -/
theorem sum_readWave_weightedKinetic_le (hτ : 0 < τ) (hδ : 0 < δ)
    (hN : readBondConst d δ τ ≤ (1 + 1 / δ) * 32 * (N : ℝ) ^ 2)
    {P : Finset (Region d L)} (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hl : 1 ≤ l) (hcard : ∀ D ∈ P, l ^ d.toNat ≤ D.card)
    (R : ℝ) (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    ∑ s : ReadOutcome d L τ P, weightedKinetic d R ϕ (readWave d τ P s f) ≤
      (1 + δ) * weightedKinetic d R ϕ f +
        (1 + 1 / δ) * (64 * d.toReal) *
          (R ^ 2 * (N : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) * weightedOccupation ϕ f :=
  (sum_readWave_weightedKinetic_le_const hτ hδ hP hl hcard R ϕ f).trans
    (add_le_add le_rfl (read_error_le hN l R ϕ f))

end WeakExchange.Flex
