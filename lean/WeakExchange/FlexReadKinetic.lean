-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexKinetic
public import WeakExchange.FlexWall
public import WeakExchange.ExteriorLengths
import Mathlib

/-! # Translation averages of the smooth weighted kinetic estimates -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open Filter HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Outside (unifSiteLaw weightedKinetic weightedOccupation)
open Reading (ReadOutcome readWave readBondConst)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {d : Dim} {L l N : ℕ} [NeZero L] {τ δ : ℝ}

/-- For a fixed window width the scheduled resolution absorbs the smooth
reading constant, uniformly in the positive Young parameter. -/
theorem readBondConst_le_readings (d : Dim) (τ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
      readBondConst d δ τ ≤ (1 + 1 / δ) * 32 * (Exterior.readings R : ℝ) ^ 2 := by
  filter_upwards [Exterior.root_grows.eventually_ge_atTop (max 1 (readBondConst d 1 τ))]
    with R hR
  intro δ hδ
  obtain ⟨hr, hc⟩ := max_le_iff.mp hR
  have h₄ : Exterior.root R ≤ (Exterior.readings R : ℝ) :=
    (show Exterior.root R ≤ Exterior.root R ^ 4 by
      simpa using Exterior.power_drop hr (by decide : 1 ≤ 4)).trans (Nat.le_ceil _)
  have h₂ := le_self_pow₀ (hr.trans h₄) (by decide : (2 : ℕ) ≠ 0)
  calc
    readBondConst d δ τ = (1 + 1 / δ) * (readBondConst d 1 τ / 2) := by
      unfold readBondConst
      rw [one_div, inv_one]
      ring
    _ ≤ (1 + 1 / δ) * (32 * (Exterior.readings R : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc, hr, h₄, h₂]) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- The read family is allowed to vary with the translation. -/
theorem mean_sum_readWave_weightedKinetic_le (hτ : 0 < τ) (hδ : 0 < δ)
    (hN : readBondConst d δ τ ≤ (1 + 1 / δ) * 32 * (N : ℝ) ^ 2)
    (P : Sites d L → Finset (Region d L))
    (hP : ∀ v, (P v : Set (Region d L)).PairwiseDisjoint id)
    (hl : 1 ≤ l) (hcard : ∀ v, ∀ D ∈ P v, l ^ d.toNat ≤ D.card)
    (R : ℝ) (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    (unifSiteLaw d L).mean (fun v =>
      ∑ s : ReadOutcome d L τ (P v), weightedKinetic d R ϕ (readWave d τ (P v) s f)) ≤
      (1 + δ) * weightedKinetic d R ϕ f +
        (1 + 1 / δ) * (64 * d.toReal) *
          (R ^ 2 * (N : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) * weightedOccupation ϕ f := by
  refine le_trans ?_ ((unifSiteLaw d L).mean_const _).le
  exact (unifSiteLaw d L).mean_le fun v _ =>
    sum_readWave_weightedKinetic_le hτ hδ hN (hP v) hl (hcard v) R ϕ f

variable [Mesh]

/-- First sum over the readings at each shift. Only the common bond
majorant is then averaged against the wall indicator. -/
theorem mean_mul_l_sum_readWave_weightedWallKinetic_le_const (hτ : 0 < τ) (hδ : 0 < δ)
    (P : Sites d L → Finset (Region d L))
    (hP : ∀ v, (P v : Set (Region d L)).PairwiseDisjoint id)
    (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (hcard : ∀ v, ∀ D ∈ P v, l ^ d.toNat ≤ D.card)
    (R : ℝ) (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    (unifSiteLaw d L).mean (fun v =>
      (l : ℝ) * ∑ s : ReadOutcome d L τ (P v),
        weightedWallKinetic d l v R ϕ (readWave d τ (P v) s f)) ≤
      (1 + δ) * weightedKinetic d R ϕ f +
        (2 * d.toReal) * readBondConst d δ τ * (R ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
          weightedOccupation ϕ f := by
  let F (e : Sites d L × Sites d L) := readBondBound d l δ τ (stdSign _) ϕ e.1 e.2 f
  let B (v : Sites d L) := (bonds d L Finset.univ).filter
    (fun e => cellIdx l v e.1 ≠ cellIdx l v e.2)
  have hsum (v : Sites d L) :
      (∑ s : ReadOutcome d L τ (P v),
        weightedWallKinetic d l v R ϕ (readWave d τ (P v) s f)) ≤
      R ^ 2 * ∑ e ∈ B v, F e := by
    unfold weightedWallKinetic
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
      sum_readWave_weightedOrdCost_le hτ hδ (hP v) hl (hcard v) (stdSign _) ϕ e.1 e.2 f)
      (sq_nonneg R)
  have hm := mean_wall_sum_le hl h2lL F
    (fun e => readBondBound_nonneg l hδ τ (stdSign _) ϕ e.1 e.2 f)
  have hlp : (0 : ℝ) < l := by exact_mod_cast hl
  rw [Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left ((unifSiteLaw d L).mean_le fun v _ => hsum v)
    hlp.le).trans ?_
  rw [Law.mean_scale, mul_left_comm (l : ℝ) (R ^ 2)]
  refine le_trans ?_ (sum_readBondBound_le hδ l R τ ϕ f)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  refine (mul_le_mul_of_nonneg_left hm hlp.le).trans_eq ?_
  rw [← mul_assoc, mul_one_div_cancel hlp.ne', one_mul]

/-- The averaged wall estimate with the same constants as the phase bound. -/
theorem mean_mul_l_sum_readWave_weightedWallKinetic_le (hτ : 0 < τ) (hδ : 0 < δ)
    (hN : readBondConst d δ τ ≤ (1 + 1 / δ) * 32 * (N : ℝ) ^ 2)
    (P : Sites d L → Finset (Region d L))
    (hP : ∀ v, (P v : Set (Region d L)).PairwiseDisjoint id)
    (hl : 1 ≤ l) (h2lL : 2 * l ≤ L) (hcard : ∀ v, ∀ D ∈ P v, l ^ d.toNat ≤ D.card)
    (R : ℝ) (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H) :
    (unifSiteLaw d L).mean (fun v =>
      (l : ℝ) * ∑ s : ReadOutcome d L τ (P v),
        weightedWallKinetic d l v R ϕ (readWave d τ (P v) s f)) ≤
      (1 + δ) * weightedKinetic d R ϕ f +
        (1 + 1 / δ) * (64 * d.toReal) *
          (R ^ 2 * (N : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) * weightedOccupation ϕ f :=
  (mean_mul_l_sum_readWave_weightedWallKinetic_le_const hτ hδ P hP hl h2lL hcard R ϕ f).trans
    (add_le_add le_rfl (read_error_le hN l R ϕ f))

end WeakExchange.Flex
