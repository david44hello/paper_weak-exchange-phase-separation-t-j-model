-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVBudget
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

/-- Average the translated fractions over precisely the cubes that are
charged. This definition also gives zero when there are no surface cubes. -/
def surfaceMean (q : ℕ) (O : Region .d3 L) (F : Sites .d3 L → ℝ) : ℝ :=
  (∑ z ∈ surfaceCubes .d3 q O, F z) / (surfaceCubes .d3 q O).card

lemma surfaceMean_le {F : Sites .d3 L → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ surfaceCubes .d3 q O, F z ≤ c) : surfaceMean q O F ≤ c := by
  by_cases he : surfaceCubes .d3 q O = ∅
  · simpa [surfaceMean, he] using hc
  have hn : (0:ℝ) < (surfaceCubes .d3 q O).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  refine (div_le_iff₀ hn).mpr ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma price_sum (O : Region .d3 L) (q : ℕ) (R w a Ce Cb : ℝ) (E B : Sites .d3 L → ℝ) :
    (∑ z ∈ surfaceCubes .d3 q O,
      (a/w + Ce*E z + Cb*B z) * ((q:ℝ)/R)^2) =
      secondPrice q R w a Ce Cb (surfaceMean q O E) (surfaceMean q O B) O := by
  by_cases he : surfaceCubes .d3 q O = ∅
  · simp [secondPrice, area, he]
  have hn : (0:ℝ) < (surfaceCubes .d3 q O).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  unfold secondPrice area surfaceMean
  rw [← mul_assoc]
  refine congrArg (· * ((q:ℝ)/R)^2) ?_
  field_simp

lemma avg_sum (hq : 2 ≤ q) (Y : Region .d3 L)
    (F : Sites .d3 L → Draw .d3 L q m l → Sites .d3 L → ℝ) :
    avg hq (fun a t => ∑ z ∈ Y, F z a t) = ∑ z ∈ Y, avg hq (F z) := by
  unfold avg
  simp only [Law.mean_sum _ Y (fun z t => F z _ t)]
  exact Law.mean_sum _ Y (fun z a => (Outside.unifSiteLaw .d3 L).mean (F z a))

/-- Sum the integrated non-full charges on the original second-side grid. -/
theorem area_budget (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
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
      avg hq (cost hp K O τ η' ς ζ A hg hj) ≤
        secondPrice q R w (baseRate A) (emptyRate A) (badRate w η ς ζ A) νe νb O := by
  intro O νb νe hj
  rw [avg_cost hq hp K hτ]
  refine le_trans ?_ (price_sum O q R w (baseRate A) (emptyRate A) (badRate w η ς ζ A)
    (emptyFraction hp hτ q K η g) (badFraction hp hτ q K η g)).le
  exact Finset.sum_le_sum fun z hz => cube_budget hq D hp hS (Finset.mem_filter.mp hz).1 K
    hw hR hl hs hτ ha hb hc he hg hA ς ζ hj

end WeakExchange.SecondCrude.BV
