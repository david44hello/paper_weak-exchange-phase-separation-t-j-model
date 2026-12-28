-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVShift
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

lemma uniform_bound {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (π : Law X) {F : X × Y → ℝ} {G : Y → ℝ}
    (h : ∀ y, π.mean (fun x => F (x,y)) ≤ G y) :
    (π.withUniform Y).mean F ≤ (∑ y, G y) / (Fintype.card Y:ℝ) := by
  rw [Law.mean_withUniform]
  simp only [div_eq_inv_mul]
  rw [Law.mean_scale, Law.mean_sum _ Finset.univ (fun y x => F (x,y))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)

/-- The complete observables use the very partition used to obtain the
exterior. Averaging in this order keeps the factor 1/w on the empty term. -/
theorem placement (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let π := (law hq).withUniform (Part L m l)
    ∀ hi : ∀ a : Sample L q m l, (region T O a).Nonempty,
      π.mean (read hp T O τ hg hi (bad K η' q z)) ≤
        badScale w η / s * smoothPartBeta hp hτ q K η g z ∧
      π.mean (read hp T O τ hg hi (empty K η' q z)) ≤
        emptyScale / s * smoothPartEmpty hp hτ q K η g z +
          w^2 * badScale w η / s * smoothPartBeta hp hτ q K η g z := by
  intro O T s π hi
  have h (u : Part L m l) := mean_shift hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg u hi
  constructor
  · refine (uniform_bound (law hq) (fun u => (h u).1)).trans_eq ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    rfl
  · refine (uniform_bound (law hq) (fun u => (h u).2)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
      mul_div_assoc, mul_div_assoc]
    rfl

/-- Lift a side observable to the joint draw and translated real reference.
The shift and the second partition select the surface and all the readings. -/
def joint (hp : ValidCellParams L m l) (T : ℕ) (O : Region .d3 L) (τ : ℝ)
    (hg : nsq g = 1) (hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty)
    (F : Region .d3 L → Pair .d3 L → ℝ) (a : Draw .d3 L q m l) (t : Sites .d3 L) :=
  let B := ExteriorBoxes.snapped hp (outerSet T O) (shiftToSite a.1.1) a.2 (hj a)
  let r := B.side τ (embed_unit ((shift_nsq t g).trans hg))
  ∫ ω, r.mass ω * F (right T O a) (r.pair ω) ∂readMeasure (right T O a) τ B.family ↥B.family

lemma nonempty_sample (hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty)
    (a : Sample L q m l) : (region T O a).Nonempty := hj ((a.1,a.2),a.2)

lemma avg_joint (hq : 2 ≤ q) (hp : ValidCellParams L m l) (τ : ℝ)
    (hg : nsq g = 1) (hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty)
    (F : Region .d3 L → Pair .d3 L → ℝ) :
    avg hq (joint hp T O τ hg hj F) = (Outside.unifSiteLaw .d3 L).mean fun t =>
      ((law hq).withUniform (Part L m l)).mean
        (read hp T O τ ((shift_nsq t g).trans hg) (nonempty_sample hj) F) :=
  avg_sample hq (fun a t => read hp T O τ ((shift_nsq t g).trans hg) (nonempty_sample hj) F a)

theorem translated (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let ν := Outside.unifSiteLaw .d3 L
    ∀ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
      avg hq (joint hp T O τ hg hj (bad K η' q z)) ≤
        badScale w η / s * ν.mean (fun t => smoothPartBeta hp hτ q K η (shift t g) z) ∧
      avg hq (joint hp T O τ hg hj (empty K η' q z)) ≤
        emptyScale / s * ν.mean (fun t => smoothPartEmpty hp hτ q K η (shift t g) z) +
          w^2 * badScale w η / s * ν.mean (fun t => smoothPartBeta hp hτ q K η (shift t g) z) := by
  intro O T s ν hj
  have ht (t : Sites .d3 L) := placement hq D hp hS hz K hw hR hl hs hτ ha hb hc he
    ((shift_nsq t g).trans hg) (nonempty_sample hj)
  rw [avg_joint, avg_joint, ← ν.mean_scale, ← ν.mean_scale, ← ν.mean_scale, ← ν.mean_add]
  exact ⟨ν.mean_le fun t _ => (ht t).1,ν.mean_le fun t _ => (ht t).2⟩

end WeakExchange.SecondCrude.BV
