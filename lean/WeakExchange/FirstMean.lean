-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FirstRead
import Mathlib

/-! # Uniform shell coefficients for the quartic placement -/

@[expose] public section
noncomputable section
namespace WeakExchange.FirstPrice
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb GluePrice JointState HotCubes MeasureTheory Filter
open scoped Classical

open ReadingMatch CrudeApply WeakExchange.Geometry
variable {L q m l : ℕ} [NeZero L] {R w η η' τ ς ζ : ℝ} {f : Wave .d3 L}
  {O : Region .d3 L} {z : Sites .d3 L}

def emptyRate : ℝ := 2 * (8:ℝ)^3 * 90
def badRate (w η : ℝ) := 90 * w * cellsTypesConst .d3 w (2*η)

abbrev law (L : ℕ) [NeZero L] (hq : 2 ≤ q) (m l : ℕ) :=
  draw L m l (quarticIsBoundedShiftLaw Dim.d3.toNat hq)

set_option maxHeartbeats 800000 in
/-- The factor w in the probability of meeting a cell cancels the ratio
of a shell charge to cell volume. Only the bad-cell coefficients depend on w. -/
theorem shell_means (hp : ValidCellParams L m l) (D : Grid .d3 L q)
    (K : Cells .d3 L R w) (hq : 2 ≤ q) (hw : 1 ≤ w) (hR : 2 ≤ R)
    (hL : 2*q < L) (h40 : 40*w*R ≤ q) (hlR : (l:ℝ) ≤ R)
    {S : Region .d3 L} (hS : S ⊆ corners .d3 L q)
    (hτ : 0 < τ) (he : 0 < η') (he' : 2*η' < rhoStarConst .d3)
    (hη : 0 < η) (hη' : 2*η ≤ cellsEta0 .d3 w η')
    (hu : nsq f = 1) (hz : z ∈ corners .d3 L q) :
    let O := S.biUnion (cube q)
    let s := (q:ℝ)/R
    let β := smoothPartBeta hp hτ q K η f z
    let v := smoothPartEmpty hp hτ q K η f z
    let π := law L hq m l
    π.mean (bad hp K O τ η' hu z) ≤ badRate w η/s * β ∧
    π.mean (empty hp K O τ η' hu z) ≤ emptyRate/s * v + w^2*badRate w η/s * β ∧
    ∀ i, 0 < π.weight i → empty hp K O τ η' hu z i ≤ shellCap * s^2 := by
  intro O s β v π
  have hw' := zero_lt_one.trans_le hw
  have hr : 0 < R := by linarith
  have hwr : R ≤ w*R := le_mul_of_one_le_left hr.le hw
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (by omega)) hr
  have h6 : 6*w*R ≤ q := by linarith only [hwr,h40,hr]
  have h80 : 80*w*R ≤ L := by
    linarith only [h40,show (2:ℝ)*q < L by exact_mod_cast hL]
  have hlq : 8*l ≤ q := by
    have : (8:ℝ)*l ≤ q := by linarith only [hwr,h40,hr,hlR]
    exact_mod_cast this
  have hcol : 10*w*R + 6*(l:ℝ) ≤ q := by linarith only [hwr,h40,hr,hlR]
  have hsurf := (placement_quartic_cornerCubeUnion_surfaceLaw hp D.divides hlq hcol hS).1
  have h := placement_mean_cubeB_cubeV_le_smoothPart hp D K hw (by linarith) h80 h40 hS
    (quarticIsBoundedShiftLaw Dim.d3.toNat hq) hsurf hτ he he' hη hη' hu hz
  let P := (Dim.d3.toNat : ℝ)*2*(11*w+4*(l:ℝ)/R)
  have hP : P ≤ 90*w := by
    have hh : 4*(l:ℝ)/R ≤ 4 := (div_le_iff₀ hr).mpr (by linarith)
    have hd : (Dim.d3.toNat:ℝ) = 3 := by norm_num [Dim.toNat]
    unfold P
    rw [hd]
    linarith
  have hpw : P/w ≤ 90 := (div_le_iff₀ hw').mpr hP
  have hβ : 0 ≤ β := smoothPartBeta_nonneg ..
  have hv : 0 ≤ v := smooth_empty_nonneg hp hτ q K η f z hr
  have hk : P*cellsTypesConst .d3 w (2*η) ≤ badRate w η :=
    mul_le_mul_of_nonneg_right hP (cellsTypesConst_pos .d3 hw'.le (by positivity)).le
  refine ⟨h.1.trans ?_,h.2.trans ?_,empty_cap hp K hτ η' hu z hq hL hR hw h6 hsurf⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hs.le) hβ
  · refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hs.le) hv
      exact mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ 2*(8:ℝ)^3)
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hs.le) hβ
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (sq_nonneg w)

end WeakExchange.FirstPrice
