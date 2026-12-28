-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVFraction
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

open FullKeepMany

def baseRate (A : ℝ) := GluePrice.activeCellsConst .d3 * A * rateFactor .d3

def emptyRate (A : ℝ) := shellFactor .d3 A * (27 * emptyScale)

def badRate (w η ς ζ A : ℝ) :=
  badFactor .d3 w ς ζ A * (27 * badScale w η) +
    shellFactor .d3 A * (27 * (w^2 * badScale w η))

lemma rates_nn (hw : 0 < w) (hη : 0 < η) (hA : 0 ≤ A) (ς ζ : ℝ) :
    0 ≤ baseRate A ∧ 0 ≤ emptyRate A ∧ 0 ≤ badRate w η ς ζ A := by
  have := rateFactor_pos .d3
  have := GluePrice.activeCellsConst_pos .d3
  have := shellFactor_pos hA .d3
  have := badFactor_pos hA hw .d3 ς ζ
  have := badScale_nn hw.le hη
  unfold baseRate emptyRate badRate emptyScale
  exact ⟨by positivity,by positivity,by positivity⟩

lemma avg_entry (hq : 2 ≤ q) (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (hτ : 0 < τ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty) (z : Sites .d3 L) (η' ς ζ A : ℝ) :
    avg hq (joint hp T O τ hg hj (entry K q η' ς ζ A z)) =
      badFactor .d3 w ς ζ A * avg hq (joint hp T O τ hg hj (bad K η' q z)) +
      cubeRate .d3 A w * ((q:ℝ)/R)^2 +
      shellFactor .d3 A * avg hq (joint hp T O τ hg hj (empty K η' q z)) := by
  have he (a : Draw .d3 L q m l) (t : Sites .d3 L) :
      joint hp T O τ hg hj (entry K q η' ς ζ A z) a t =
        badFactor .d3 w ς ζ A * joint hp T O τ hg hj (bad K η' q z) a t +
        cubeRate .d3 A w * ((q:ℝ)/R)^2 +
        shellFactor .d3 A * joint hp T O τ hg hj (empty K η' q z) a t := by
    let B := ExteriorBoxes.snapped hp (outerSet T O) (shiftToSite a.1.1) a.2 (hj a)
    let r := B.side τ (embed_unit ((shift_nsq t g).trans hg))
    exact (read_entry r hτ K q η' z ς ζ A).2
  rw [funext fun a => funext (he a)]
  simp only [avg, Law.mean_add, Law.mean_scale, Law.mean_const]

/-- The Section 14.3 bound on the integral of the actual cold-cube
budget. Only the bad-fraction coefficient depends on the reading threshold
and width. The threshold on the complete reading is twice η. -/
theorem cube_budget (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) (hA : 0 ≤ A) (ς ζ : ℝ) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let νb := badFraction hp hτ q K η g z
    let νe := emptyFraction hp hτ q K η g z
    ∀ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
      avg hq (joint hp T O τ hg hj (entry K q η' ς ζ A z)) ≤
        (baseRate A / w + emptyRate A * νe + badRate w η ς ζ A * νb) * s^2 := by
  intro O T s νb νe hj
  obtain ⟨hB,hV⟩ := fractions hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg hj
  rw [avg_entry hq hp K hτ]
  have hbad := (badFactor_pos hA (by linarith : 0 < w) .d3 ς ζ).le
  have hempty := (shellFactor_pos hA .d3).le
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB hbad) le_rfl)
    (mul_le_mul_of_nonneg_left hV hempty)).trans_eq ?_
  unfold baseRate emptyRate badRate cubeRate νb νe s
  ring

/-- The sum is inside the reading integral, as in the estimate of
`FullKeepMany.exterior_cost`. -/
def cost (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ η' ς ζ A : ℝ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty) :=
  joint hp (gap R w) O τ hg hj fun I p =>
    ∑ z ∈ surfaceCubes .d3 q O, cubeBudget K q I η' ς ζ A p ∅ z

theorem avg_cost (hq : 2 ≤ q) (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (hτ : 0 < τ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty) (η' ς ζ A : ℝ) :
    avg hq (cost hp K O τ η' ς ζ A hg hj) =
      ∑ z ∈ surfaceCubes .d3 q O, avg hq (joint hp (gap R w) O τ hg hj (entry K q η' ς ζ A z)) := by
  let Y := surfaceCubes .d3 q O
  let F := fun z => joint hp (gap R w) O τ hg hj (entry K q η' ς ζ A z)
  have hh (a : Draw .d3 L q m l) (t : Sites .d3 L) :
      cost hp K O τ η' ς ζ A hg hj a t = ∑ z ∈ Y, F z a t := by
    let B := ExteriorBoxes.snapped hp (outerSet (gap R w) O) (shiftToSite a.1.1) a.2 (hj a)
    let r := B.side τ (embed_unit ((shift_nsq t g).trans hg))
    unfold cost joint
    dsimp only
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun z _ => (read_entry r hτ K q η' z ς ζ A).1
  rw [funext fun a => funext (hh a)]
  unfold avg
  simp only [Law.mean_sum _ Y (fun z t => F z _ t)]
  exact Law.mean_sum _ Y (fun z a => (Outside.unifSiteLaw .d3 L).mean (F z a))

end WeakExchange.SecondCrude.BV
