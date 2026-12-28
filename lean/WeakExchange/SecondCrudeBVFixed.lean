-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVCells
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

abbrev Part (L m l : ℕ) := PartSample Dim.d3.toNat L m l
abbrev Shifts (q : ℕ) := ShiftSample Dim.d3.toNat q
abbrev Sample (L q m l : ℕ) := CrudeApply.Sample .d3 L q m l

def law (hq : 2 ≤ q) := shiftLaw (quarticIsBoundedShiftLaw Dim.d3.toNat hq)

def region (T : ℕ) (O : Region .d3 L) (a : Sample L q m l) :=
  secondSurface m l T O (shiftToSite a.1) a.2

lemma thick (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hlT : l ≤ T) (hTq : 16*T ≤ q) (hS : S ⊆ corners .d3 L q)
    (a : Sample L q m l) :
    ThickBoxes .d3 q (region T (S.biUnion (cube q)) a)ᶜ := by
  obtain ⟨U, he, hu⟩ := (secondSurface_box_union_sides hp a.2
    (cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) D.positive D.divides)
    (by omega) hlT hTq (cornerPlaneGrid_isBoxUnion .d3 D.positive D.divides hS)
    (shiftToSite a.1)).2
  unfold region
  rw [he]
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  refine thickBoxes_of_box_cover (by omega) fun x hx => ?_
  obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
  exact ⟨⟨B.corner,B.side⟩,hxB,Finset.subset_biUnion_of_mem TorusBox.sites hB,hu B hB⟩

/-- The cell cost can depend on the second partition, which stays fixed
throughout this average over the common shift. -/
lemma active_mean (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hR : 0 < R) (hw : 1 ≤ w) (hl : (l:ℝ) ≤ R) (hT : (T:ℝ) ≤ 11*w*R)
    (hk : K.k ≤ q) (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (u : Part L m l) (F : Sites .d3 L → ℝ) (hF : ∀ x, 0 ≤ F x) :
    let O := S.biUnion (cube q)
    let I := fun v : Shifts q => region T O (v,u)
    (∀ v, (I v).Nonempty) →
    (law hq).mean (fun v => ∑ x ∈ cubeActiveCells K q (I v) z, F x) ≤
      (240*w / ((q:ℝ)/R)) * ∑ x ∈ K.inside (enlarged .d3 L q z), F x := by
  intro O I hi
  let Y := K.inside (enlarged .d3 L q z)
  let f := fun (x : Sites .d3 L) (v : Shifts q) =>
    F x * (if (I v).Nonempty ∧ x ∈ cubeActiveCells K q (I v) z then (1:ℝ) else 0)
  have he (v : Shifts q) : (∑ x ∈ cubeActiveCells K q (I v) z, F x) = ∑ x ∈ Y, f x v := by
    simp only [f, hi v, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.mpr (cubeActiveCells_subset_inside_enlarged D K hk _ hz)]
  simp_rw [he]
  rw [Law.mean_sum _ Y f, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only [f]
  rw [Law.mean_scale, mul_comm _ (F x)]
  refine mul_le_mul_of_nonneg_left ?_ (hF x)
  have hh := prob_active hp D hR hw hl hT K hS
    (quarticIsBoundedShiftLaw Dim.d3.toNat hq) u z x
  refine hh.trans_eq ?_
  norm_num [Dim.toNat]
  ring

/-- A partial-label expectation on the actual second side. -/
def read (hp : ValidCellParams L m l) (T : ℕ) (O : Region .d3 L) (τ : ℝ)
    (hg : nsq g = 1) (hi : ∀ a : Sample L q m l, (region T O a).Nonempty)
    (F : Region .d3 L → Pair .d3 L → ℝ) (a : Sample L q m l) :=
  let B := ExteriorBoxes.snapped hp (outerSet T O) (shiftToSite a.1) a.2 (hi a)
  let r := B.side τ (embed_unit hg)
  ∫ ω, r.mass ω * F (region T O a) (r.pair ω) ∂readMeasure (region T O a) τ B.family ↥B.family

def bad (K : Cells .d3 L R w) (η' : ℝ) (q : ℕ) (z : Sites .d3 L) (I : Region .d3 L)
    (p : Pair .d3 L) := badSample K η' q I p z

def empty (K : Cells .d3 L R w) (η' : ℝ) (q : ℕ) (z : Sites .d3 L) (I : Region .d3 L)
    (p : Pair .d3 L) := emptySample K η' q I p z

def setup (hp : ValidCellParams L m l) (hτ : 0 < τ) (g : Wave .d3 L) (u : Part L m l) :=
  (partReadCells hp u).setup hτ (waveAmp g)

/-- Compare both exterior statistics on a draw with the same complete
smooth reading, independent of the position of the boundary. -/
lemma per_draw (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hL : 80*w*R ≤ (L:ℝ)) (hq : 40*w*R ≤ (q:ℝ))
    (hτ : 0 < τ) (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) (hi : ∀ a : Sample L q m l, (region T O a).Nonempty)
    (a : Sample L q m l) (hE : ThickBoxes .d3 q (region T O a)ᶜ) (z : Sites .d3 L) :
    let M := setup hp hτ g a.2
    let c := cellsTypesConst .d3 w (2*η)
    let Y := cubeActiveCells K q (region T O a) z
    read hp T O τ hg hi (bad K η' q z) a ≤ c * ∑ x ∈ Y, badCell M K (2*η) x ∧
    read hp T O τ hg hi (empty K η' q z) a ≤
      w^2 * ∑ x ∈ Y, (2 * emptyCell M K (2*η) x + c * badCell M K (2*η) x) := by
  intro M c Y
  have ht := snapped_cubeB_cubeV_le_partReadCells K hw hR hL hq hp (outerSet T O)
    (shiftToSite a.1) a.2 (hi a) hE hτ ha hb (by linarith : 0 < 2*η) he
    ((nsq_unitCplxWave g).trans hg) z
  rw [coordAmp_unitCplxWave] at ht
  have hn : 0 ≤ c := (cellsTypesConst_pos .d3 (zero_le_one.trans hw) (by linarith : 0 < 2*η)).le
  refine ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg w))⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (cubeEmptyShellCells_subset_cubeActiveCells hw K q
    (region T O a) z) fun x _ _ => add_nonneg
      (mul_nonneg zero_le_two (empty_nn M K (2*η) x)) (mul_nonneg hn (bad_nn M K (2*η) x))

end WeakExchange.SecondCrude.BV
