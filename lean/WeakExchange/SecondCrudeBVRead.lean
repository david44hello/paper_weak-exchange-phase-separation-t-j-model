-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVPlacement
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

/-- The entire cube entry on the second side, where no cube is hot. -/
def entry (K : Cells .d3 L R w) (q : ℕ) (η' ς ζ A : ℝ) (z : Sites .d3 L)
    (I : Region .d3 L) (p : Pair .d3 L) : ℝ :=
  cubeBudget K q I η' ς ζ A p ∅ z

section Reading

variable {I : Region .d3 L} {P : Finset (Region .d3 L)} {ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  (r : Side I τ P ι κ) (hτ : 0 < τ) (K : Cells .d3 L R w) (q : ℕ)
  (η' : ℝ) (z : Sites .d3 L)

include hτ in
lemma bad_integrable :
    Integrable (fun ω => r.mass ω * bad K η' q z I (r.pair ω)) (readMeasure I τ P ι) := by
  unfold bad badSample
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun x _ => ?_
  refine weighted_integrable (r.normal hτ).1 (fun _ => nsqSide_nonneg _)
    (Measurable.ite (r.mPair.measurableSet_eBad R η' Iᶜ (K.large x))
      (measurable_const.add (r.mPair.measurable_localTrace (K.large x ∩ Iᶜ)))
      measurable_const) (C := 1 + ((K.large x ∩ Iᶜ).card:ℝ)) fun ω => ?_
  split
  · exact ⟨add_nonneg zero_le_one ((r.pair ω).localTrace_nonneg _),
      by linarith only [(r.pair ω).localTrace_le_card (K.large x ∩ Iᶜ)]⟩
  · exact ⟨le_rfl,by positivity⟩

include hτ in
lemma empty_integrable :
    Integrable (fun ω => r.mass ω * empty K η' q z I (r.pair ω)) (readMeasure I τ P ι) := by
  have hc (p : Pair .d3 L) :
      empty K η' q z I p = w^2 * ∑ x ∈ cubeEmptyShellCells K q I z,
        if p.eEmpty η' Iᶜ (K.large x) then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [hc, mul_left_comm (r.mass _) (w^2), Finset.mul_sum]
  refine integrable_finsetSum _ fun x _ => ?_
  refine Integrable.const_mul (weighted_integrable (r.normal hτ).1 (fun _ => nsqSide_nonneg _)
    (Measurable.ite (r.mPair.measurableSet_eEmpty η' Iᶜ (K.large x))
      measurable_const measurable_const) (C := 1) ?_) _
  intro ω
  split <;> simp

include hτ in
theorem read_entry (ς ζ A : ℝ) :
    let ν := readMeasure I τ P ι
    let G := fun ω => r.mass ω * entry K q η' ς ζ A z I (r.pair ω)
    Integrable G ν ∧ (∫ ω, G ω ∂ν) =
      badFactor .d3 w ς ζ A * cubeB ν r.mass K η' q I r.pair z +
      cubeRate .d3 A w * ((q:ℝ)/R)^2 + shellFactor .d3 A * cubeV ν r.mass K η' q I r.pair z := by
  intro ν G
  let b := badFactor .d3 w ς ζ A
  let e := shellFactor .d3 A
  let c := cubeRate .d3 A w * ((q:ℝ)/R)^2
  have he : G = fun ω => b * (r.mass ω * bad K η' q z I (r.pair ω)) +
      r.mass ω * c + e * (r.mass ω * empty K η' q z I (r.pair ω)) := by
    funext ω
    simp only [G,entry,cubeBudget,Finset.notMem_empty,↓reduceIte,mul_add,bad,empty,b,c,e]
    change _ * (_ * _) + _ * (cubeRate .d3 A w * ((q:ℝ)/R)^2) + _ = _
    ring
  have ib := (bad_integrable r hτ K q η' z).const_mul b
  have ic := (r.normal hτ).1.mul_const c
  have ie := (empty_integrable r hτ K q η' z).const_mul e
  rw [he]
  refine ⟨(ib.add ic).add ie,?_⟩
  refine (integral_add' (ib.add ic) ie).trans ?_
  rw [integral_add' ib ic,
    integral_const_mul, integral_mul_const, (r.normal hτ).2, one_mul, integral_const_mul]
  rfl

end Reading

end WeakExchange.SecondCrude.BV
