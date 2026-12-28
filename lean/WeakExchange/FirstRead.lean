-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FirstCap
public import WeakExchange.AngleHot
public import WeakExchange.ReadingMatchSurface
public import WeakExchange.GlueAverageMarginal
import Mathlib

/-! # The two shell charges on the first read space -/

@[expose] public section
noncomputable section
namespace WeakExchange.FirstPrice
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb GluePrice JointState HotCubes MeasureTheory Filter
open scoped Classical

open ReadingMatch CrudeApply WeakExchange.Geometry
variable {L q m l : ℕ} [NeZero L] {R w η η' τ ς ζ : ℝ} {f : Wave .d3 L}
  {O : Region .d3 L} {z : Sites .d3 L}

def bad (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ η' : ℝ) (hu : nsq f = 1) (z : Sites .d3 L) (a : Sample .d3 L q m l) : ℝ :=
  let I := inside O a
  if hi : I.Nonempty then
    let r := primary hp O a τ ((nsq_unitCplxWave f).trans hu) hi
    cubeB (readMeasure I τ (boxes O a) ↥(boxes O a)) r.mass K η' q I r.pair z
  else 0

def empty (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ η' : ℝ) (hu : nsq f = 1) (z : Sites .d3 L) (a : Sample .d3 L q m l) : ℝ :=
  let I := inside O a
  if hi : I.Nonempty then
    let r := primary hp O a τ ((nsq_unitCplxWave f).trans hu) hi
    cubeV (readMeasure I τ (boxes O a) ↥(boxes O a)) r.mass K η' q I r.pair z
  else 0

lemma bad_nonneg (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ η' : ℝ) (hu : nsq f = 1) (z : Sites .d3 L) (a : Sample .d3 L q m l) :
    0 ≤ bad hp K O τ η' hu z a := by
  unfold bad
  dsimp only
  split
  · exact cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _
  · exact le_rfl

lemma smooth_empty_nonneg (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (q : ℕ) (K : Cells .d3 L R w) (η : ℝ) (f : Wave .d3 L) (z : Sites .d3 L)
    (hR : 0 < R) :
    0 ≤ smoothPartEmpty hp hτ q K η f z := by
  unfold smoothPartEmpty
  refine div_nonneg (Finset.sum_nonneg fun u _ => integral_nonneg fun σ => ?_) (Nat.cast_nonneg _)
  refine mul_nonneg (((partReadCells hp u).setup hτ (waveAmp f)).fullWeight_nonneg σ) ?_
  unfold Cells.rawEmptyVolume
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · unfold vol
    positivity
  · exact le_rfl

def shellCap := activeCellsConst .d3 * 12

lemma shellCap_pos : 0 < shellCap := mul_pos (activeCellsConst_pos _) (by norm_num)

lemma empty_cap (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (hτ : 0 < τ) (η' : ℝ) (hu : nsq f = 1) (z : Sites .d3 L)
    (hq : 2 ≤ q) (hL : 2*q < L) (hR : 2 ≤ R) (hw : 1 ≤ w) (h6 : 6*w*R ≤ q)
    (hlaw : SurfaceLaw .d3 R w 12 q O
      (placement m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq) O))
    (a : Sample .d3 L q m l)
    (ha : 0 < (draw L m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq)).weight a) :
    empty hp K O τ η' hu z a ≤ shellCap * ((q:ℝ)/R)^2 := by
  let I := inside O a
  have hi : 0 < (placement m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq) O).weight I :=
    (Law.weight_map_pos_iff (draw L m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq))
      (inside O) I).mpr ⟨a,ha,rfl⟩
  have ht := card_activeCells_cube_le (by omega : 1 ≤ q) (by omega) hL hR hw h6 K
    (hlaw.1 I hi).2.2.1 z
  have hw' := zero_lt_one.trans_le hw
  let H := shellCap * ((q:ℝ)/R)^2
  have hH : 0 ≤ H := mul_nonneg shellCap_pos.le (sq_nonneg _)
  unfold empty
  dsimp only
  split
  · rename_i h
    let r := primary hp O a τ ((nsq_unitCplxWave f).trans hu) h
    let ν := readMeasure I τ (boxes O a) ↥(boxes O a)
    have hs (p : Pair .d3 L) : emptySample K η' q I p z ≤ H := by
      unfold emptySample
      have hsub := (Finset.filter_subset (fun y => p.eEmpty η' Iᶜ (K.large y))
        (cubeEmptyShellCells K q I z)).trans (cubeEmptyShellCells_subset_cubeActiveCells hw K q I z)
      have hd := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)).trans ht
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
      change w^2 * (shellCap * (((q:ℝ)/R)/w)^2) = shellCap * ((q:ℝ)/R)^2
      field_simp
    change (∫ ω, r.mass ω * emptySample K η' q I (r.pair ω) z ∂ν) ≤ H
    obtain ⟨hin,hunit⟩ := r.normal hτ
    refine (integral_mono_of_nonneg
      (Eventually.of_forall fun ω => mul_nonneg (nsqSide_nonneg (r.f ω))
        (emptySample_nonneg hw'.le K η' q I (r.pair ω) z)) (hin.mul_const H)
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left (hs (r.pair ω))
        (nsqSide_nonneg (r.f ω)))).trans_eq ?_
    rw [integral_mul_const,hunit,one_mul]
  · exact hH

end WeakExchange.FirstPrice
