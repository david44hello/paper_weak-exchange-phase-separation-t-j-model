-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVArea
public import WeakExchange.FullChargeBudget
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

/-- All terms multiplying the translated bad fraction, including the
bad cells adjacent to full ones. -/
def fullBadRate (w η ς ζ A : ℝ) :=
  FullCharge.totalBadFactor .d3 w ς ζ A * (27 * badScale w η) +
    FullKeepMany.shellFactor .d3 A * (27 * (w^2 * badScale w η))

lemma fullBadRate_nn (hw : 0 < w) (hη : 0 < η) (hA : 0 ≤ A) (ς ζ : ℝ) :
    0 ≤ fullBadRate w η ς ζ A := by
  have := FullCharge.totalBadFactor_pos .d3 hw hA ς ζ
  have := FullKeepMany.shellFactor_pos hA .d3
  have := badScale_nn hw.le hη
  unfold fullBadRate
  positivity

/-- The right side of the measured construction at the given grid K.
Both the reference and its box partition are the ones in the trial. -/
def fullPrice (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ η' ς ζ A : ℝ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty)
    (z : Sites .d3 L) (a : Draw .d3 L q m l) (t : Sites .d3 L) :=
  let B := ExteriorBoxes.snapped hp (outerSet (gap R w) O) (shiftToSite a.1.1) a.2 (hj a)
  let r := B.side τ (embed_unit ((shift_nsq t g).trans hg))
  FullCharge.cubePrice r K q η' ς ζ A z

lemma avg_fullPrice (hq : 2 ≤ q) (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (τ η' ς ζ A : ℝ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty) (z : Sites .d3 L) :
    avg hq (fullPrice hp K O τ η' ς ζ A hg hj z) =
      FullCharge.totalAreaFactor .d3 A / w * ((q:ℝ)/R)^2 +
      FullKeepMany.shellFactor .d3 A * avg hq (joint hp (gap R w) O τ hg hj (empty K η' q z)) +
      FullCharge.totalBadFactor .d3 w ς ζ A *
        avg hq (joint hp (gap R w) O τ hg hj (bad K η' q z)) := by
  have he : fullPrice hp K O τ η' ς ζ A hg hj z = fun a t =>
      FullCharge.totalAreaFactor .d3 A / w * ((q:ℝ)/R)^2 +
      FullKeepMany.shellFactor .d3 A * joint hp (gap R w) O τ hg hj (empty K η' q z) a t +
      FullCharge.totalBadFactor .d3 w ς ζ A * joint hp (gap R w) O τ hg hj (bad K η' q z) a t :=
    rfl
  rw [he]
  simp only [avg, Law.mean_add, Law.mean_scale, Law.mean_const]

/-- Per-cube price with the full and non-full coefficients. The two
fractions are the means over translations for this specific cube. -/
theorem mean_cubePrice (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) (hA : 0 ≤ A) (ς ζ : ℝ) :
    let O := S.biUnion (cube q)
    let νb := badFraction hp hτ q K η g z
    let νe := emptyFraction hp hτ q K η g z
    ∀ hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty,
      avg hq (fullPrice hp K O τ η' ς ζ A hg hj z) ≤
        (FullCharge.totalAreaFactor .d3 A / w + emptyRate A * νe +
          fullBadRate w η ς ζ A * νb) * ((q:ℝ)/R)^2 := by
  intro O νb νe hj
  obtain ⟨hB,hV⟩ := fractions hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg hj
  rw [avg_fullPrice]
  have hb' := (FullCharge.totalBadFactor_pos .d3 (by linarith : 0 < w) hA ς ζ).le
  have he' := (FullKeepMany.shellFactor_pos hA .d3).le
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV he'))
    (mul_le_mul_of_nonneg_left hB hb')).trans_eq ?_
  unfold fullBadRate emptyRate νb νe
  ring

/-- Section 14.3 surface sum of the `FullCharge.cubePrice` term in
`mean_integral_cost_le`. The strip is accounted for separately. -/
theorem mean_cubePrice_sum (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) (hA : 0 ≤ A) (ς ζ : ℝ) :
    let O := S.biUnion (cube q)
    let νb := surfaceMean q O (badFraction hp hτ q K η g)
    let νe := surfaceMean q O (emptyFraction hp hτ q K η g)
    ∀ hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty,
      avg hq (fun a t =>
        let B := ExteriorBoxes.snapped hp (outerSet (gap R w) O) (shiftToSite a.1.1) a.2 (hj a)
        let r := B.side τ (embed_unit ((shift_nsq t g).trans hg))
        ∑ z ∈ surfaceCubes .d3 q O, FullCharge.cubePrice r K q η' ς ζ A z) ≤
      secondPrice q R w (FullCharge.totalAreaFactor .d3 A) (emptyRate A)
        (fullBadRate w η ς ζ A) νe νb O := by
  intro O νb νe hj
  refine (avg_sum hq (surfaceCubes .d3 q O) (fullPrice hp K O τ η' ς ζ A hg hj)).trans_le ?_
  refine le_trans ?_ (price_sum O q R w (FullCharge.totalAreaFactor .d3 A)
    (emptyRate A) (fullBadRate w η ς ζ A) (emptyFraction hp hτ q K η g)
      (badFraction hp hτ q K η g)).le
  exact Finset.sum_le_sum fun z hz => mean_cubePrice hq D hp hS (Finset.mem_filter.mp hz).1 K
    hw hR hl hs hτ ha hb hc he hg hA ς ζ hj

end WeakExchange.SecondCrude.BV
