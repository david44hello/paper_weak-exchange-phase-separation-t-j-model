-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVTrace
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude.BV

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
open JointState
variable {L q m l T : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}
  {K : Cells .d3 L R w} {S O : Region .d3 L} {g : Wave .d3 L} {z : Sites .d3 L}

variable {b J : ℝ}

/-- In the reference sector the discrepancy from the prescribed count is
less than one hole. -/
lemma reference_count_lower (hJ : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hsec : WeakExchange.sector .d3 L (GlueAverage.count .d3 J b L) g) (hg : nsq g = 1) :
    (1-8*b) * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) - 1 <
      occupation .d3 Finset.univ g := by
  rw [occupation_univ hsec, hg, mul_one, count_eq hJ hr, sub_lt_iff_lt_add]
  exact Nat.lt_floor_add_one _

lemma mul_fraction (hr : 0 < vol .d3 R (enlarged .d3 L q z)) (F : Sites .d3 L → ℝ) :
    vol .d3 R (enlarged .d3 L q z) * fraction R q z F =
      (Outside.unifSiteLaw .d3 L).mean F := by
  rw [fraction, ← Law.mean_scale]
  simp only [mul_div_cancel₀ _ hr.ne']

/-- Translation makes the mean occupancy density on each enlarged cube
equal to the global density. This step does not require any invariance
of the measured labels. -/
theorem fraction_account (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1)
    (hz : z ∈ corners .d3 L q) :
    occupation .d3 Finset.univ g / vol .d3 R (Finset.univ : Region .d3 L) +
      rhoStarConst .d3 * emptyFraction hp hτ q K η g z ≤
      rhoStarConst .d3 + 2*η + badFraction hp hτ q K η g z := by
  have hv := (volume D hz hr).1
  have h := (Outside.unifSiteLaw .d3 L).mean_le fun t _ =>
    smooth_account D hp K hk hoff hr hw hτ hη ((shift_nsq t g).trans hg) z
  rw [Law.mean_add, Law.mean_scale, Law.mean_add, Law.mean_const, occupation_mean hr] at h
  apply le_of_mul_le_mul_left _ hv
  rw [emptyFraction, badFraction, mul_add, mul_add _ (rhoStarConst .d3 + 2*η),
    mul_left_comm _ (rhoStarConst .d3), mul_fraction hv, mul_fraction hv,
    mul_comm _ (rhoStarConst .d3 + 2*η)]
  exact h

/-- The count error costs at most one more b in density. The threshold
error on a full or empty cell costs at most another b. -/
theorem empty_by_bad (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1) (hηb : η ≤ b * rhoStarConst .d3 / 2)
    (hn : (1-8*b) * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) - 1 <
      occupation .d3 Finset.univ g)
    (hV : 1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (hz : z ∈ corners .d3 L q) :
    rhoStarConst .d3 * emptyFraction hp hτ q K η g z ≤
      10*b*rhoStarConst .d3 + badFraction hp hτ q K η g z := by
  have hlo : (1-9*b)*rhoStarConst .d3 ≤
      occupation .d3 Finset.univ g / vol .d3 R (Finset.univ : Region .d3 L) :=
    (le_div_iff₀ (volume_pos .d3 L hr)).mpr (by linarith only [hn,hV])
  linarith only [fraction_account D hp K hk hoff hr hw hτ hη hg hz, hlo, hηb]

theorem emptyFraction_le_eleven (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1) (hηb : η ≤ b * rhoStarConst .d3 / 2)
    (hn : (1-8*b) * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) - 1 <
      occupation .d3 Finset.univ g)
    (hV : 1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (hz : z ∈ corners .d3 L q)
    (hbad : badFraction hp hτ q K η g z ≤ b * rhoStarConst .d3) :
    emptyFraction hp hτ q K η g z ≤ 11*b := by
  apply le_of_mul_le_mul_left _ (Sec1.rhoStarConst_pos .d3)
  linarith only [empty_by_bad D hp K hk hoff hr hw hτ hη hg hηb hn hV hz, hbad]

theorem emptyFraction_le (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1) (hηb : η ≤ b * rhoStarConst .d3 / 2)
    (hn : (1-8*b) * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) - 1 <
      occupation .d3 Finset.univ g)
    (hV : 1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (hb : 0 < b) (hz : z ∈ corners .d3 L q)
    (hbad : badFraction hp hτ q K η g z ≤ b * rhoStarConst .d3) :
    emptyFraction hp hτ q K η g z ≤ 16*b :=
  (emptyFraction_le_eleven D hp K hk hoff hr hw hτ hη hg hηb hn hV hz hbad).trans
    (by linarith only [hb])

end WeakExchange.SecondCrude.BV
