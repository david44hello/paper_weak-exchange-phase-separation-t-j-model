-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVRead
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

/-- Section 7 uses the volume of the actual enlarged cube, including
periodic grids on which the neighborhood wraps around. -/
def fraction (R : ℝ) (q : ℕ) (z : Sites .d3 L) (F : Sites .d3 L → ℝ) :=
  (Outside.unifSiteLaw .d3 L).mean fun t => F t / vol .d3 R (enlarged .d3 L q z)

def badFraction (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells .d3 L R w) (η : ℝ) (g : Wave .d3 L) (z : Sites .d3 L) :=
  fraction R q z fun t => smoothPartBeta hp hτ q K η (shift t g) z

def emptyFraction (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells .d3 L R w) (η : ℝ) (g : Wave .d3 L) (z : Sites .d3 L) :=
  fraction R q z fun t => smoothPartEmpty hp hτ q K η (shift t g) z

lemma empty_nonneg (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (q : ℕ) (K : Cells .d3 L R w) (η : ℝ) (g : Wave .d3 L) (z : Sites .d3 L) (hr : 0 < R) :
    0 ≤ smoothPartEmpty hp hτ q K η g z := by
  refine div_nonneg (Finset.sum_nonneg fun u _ => integral_nonneg fun σ =>
    mul_nonneg ((setup hp hτ g u).fullWeight_nonneg σ) ?_) (Nat.cast_nonneg _)
  unfold Cells.rawEmptyVolume
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · unfold vol
    positivity
  · exact le_rfl

lemma volume (D : Grid .d3 L q) (hz : z ∈ corners .d3 L q) (hr : 0 < R) :
    0 < vol .d3 R (enlarged .d3 L q z) ∧
      vol .d3 R (enlarged .d3 L q z) ≤ 27 * ((q:ℝ)/R)^3 := by
  constructor
  · have hn : (enlarged .d3 L q z).Nonempty :=
      ⟨z, Outside.cube_subset_enlarged hz (Whitney.self_mem_cube D.positive z)⟩
    exact div_pos (Nat.cast_pos.mpr hn.card_pos) (by positivity)
  · rw [Absorb.enlarged_eq_nearCube_one D.positive D.divides hz]
    simpa [Dim.toNat, show (3:ℝ)^3 = 27 by norm_num] using
      vol_nearCube hr (Nat.le_of_dvd (NeZero.pos L) D.divides) 1 z

lemma normalize (D : Grid .d3 L q) (hz : z ∈ corners .d3 L q) (hr : 0 < R)
    {C : ℝ} (hC : 0 ≤ C) {F : Sites .d3 L → ℝ} (hF : ∀ t, 0 ≤ F t) :
    C / ((q:ℝ)/R) * (Outside.unifSiteLaw .d3 L).mean F ≤
      (27*C) * fraction R q z F * ((q:ℝ)/R)^2 := by
  obtain ⟨hv,hv'⟩ := volume D hz hr
  let s := (q:ℝ)/R
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hr
  have hn : 0 ≤ fraction R q z F := Finset.sum_nonneg fun t _ =>
    mul_nonneg ((Outside.unifSiteLaw .d3 L).nonnegative t) (div_nonneg (hF t) hv.le)
  have h : (Outside.unifSiteLaw .d3 L).mean F =
      vol .d3 R (enlarged .d3 L q z) * fraction R q z F := by
    rw [fraction, ← Law.mean_scale]
    simp only [mul_div_cancel₀ _ hv.ne']
  rw [h]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv' hn)
    (div_nonneg hC hs.le)).trans_eq ?_
  change C / s * (27 * s^3 * _) = _ * s^2
  field_simp

/-- Both unweighted sample costs. The coefficient of the normalized
empty fraction is absolute. The other two coefficients may depend on w. -/
theorem fractions (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let νb := badFraction hp hτ q K η g z
    let νe := emptyFraction hp hτ q K η g z
    ∀ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
      avg hq (joint hp T O τ hg hj (bad K η' q z)) ≤
        (27 * badScale w η) * νb * s^2 ∧
      avg hq (joint hp T O τ hg hj (empty K η' q z)) ≤
        (27 * emptyScale) * νe * s^2 + (27 * (w^2 * badScale w η)) * νb * s^2 := by
  intro O T s νb νe hj
  have hr := zero_lt_one.trans_le hR
  have hn := badScale_nn (by linarith : 0 ≤ w) hc
  have hn' : 0 ≤ emptyScale := by unfold emptyScale; positivity
  obtain ⟨hB,hV⟩ := translated hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg hj
  have hβ (t) := smoothPartBeta_nonneg hp hτ q K η (shift t g) z
  have hE (t) := empty_nonneg hp hτ q K η (shift t g) z hr
  exact ⟨hB.trans (normalize D hz hr hn hβ),hV.trans (add_le_add
    (normalize D hz hr hn' hE) (normalize D hz hr (mul_nonneg (sq_nonneg w) hn) hβ))⟩

end WeakExchange.SecondCrude.BV
