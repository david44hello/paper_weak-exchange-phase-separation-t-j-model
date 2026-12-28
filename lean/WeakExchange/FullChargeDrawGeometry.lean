-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullCharge
public import WeakExchange.GlueAverageDirections
public import WeakExchange.CrudeApplyStripCover
import Mathlib

/-! # Two placements on the support of one joint draw -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

open HubbardCoexistence.Phys MeasureTheory CellSurface GlueAverage
open WeakExchange.Geometry CrudeApply

variable {d : Dim} {L q p l kc h k : ℕ} [NeZero L]
  {R w ς ζ η μ τ : ℝ} {I O S : Region d L} {f g : Wave d L}

/-- The second partition retains the shift of the first. -/
abbrev secondSample (z : Draw d L q p l) : Sample d L q p l := (z.1.1,z.2)

/-- Positive paired weight gives positive weight for both snapped regions,
including the second region at the original offset. -/
theorem draw_support (hq : 2 ≤ q) (O : Region d L) (T : ℕ)
    (z : Draw d L q p l) (hz : 0 < (draws d L hq p l).weight z) :
    let hshift := quarticIsBoundedShiftLaw d.toNat hq
    0 < (placement p l hshift O).weight (left O z) ∧
      0 < (secondPlacement p l T hshift O).weight (right T O z) := by
  intro hshift
  have h₁ : 0 < (CrudeApply.draw L p l hshift).weight z.1 := by
    change 0 < (CrudeApply.draw L p l hshift).weight z.1 /
      (Fintype.card (PartSample d.toNat L p l):ℝ) at hz
    exact (div_pos_iff_of_pos_right (by positivity)).mp hz
  have h₂ : 0 < (CrudeApply.draw L p l hshift).weight (secondSample z) := h₁
  exact ⟨(Law.weight_map_pos_iff (CrudeApply.draw L p l hshift) (inside O) (left O z)).mpr
      ⟨z.1,h₁,rfl⟩,
    (Law.weight_map_pos_iff (CrudeApply.draw L p l hshift) (inside (outerSet T O))
      (right T O z)).mpr ⟨secondSample z,h₂,rfl⟩⟩

/-- Both collars are covered by cubes of the original region O. -/
def drawSurface (R w : ℝ) (q : ℕ) (O I : Region d L) : Prop :=
  ThickBoxes d q Iᶜ ∧
    (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ 24) ∧
    ExceptionMap.Localized R w q O I

theorem draw_surfaces (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hS : S ⊆ corners d L q) (z : Draw d L q p l)
    (hz : 0 < (draws d L hq p l).weight z) :
    let O := S.biUnion (cube q)
    drawSurface R w q O (left O z) ∧ drawSurface R w q O (right (gap R w) O z) := by
  intro O
  obtain ⟨ha,hb,_,_,hc⟩ := gap_bounds hR hw hl hs
  have hq0 : 0 < q := by omega
  have hqL := Nat.le_of_dvd (NeZero.pos L) hd
  have hdim : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hprim : 10*w*R + 6*(l:ℝ) ≤ q := by
    push_cast at hc
    linarith only [hc,Nat.cast_nonneg (α := ℝ) (gap R w)]
  have hgrid := cornerPlaneGrid_hasMinGap (d := d.toNat) hq0 hd
  have hO := cornerPlaneGrid_isBoxUnion d hq0 hd hS
  have hv := validCellParams_iff_cellParams.mpr hp
  have hshift := quarticIsBoundedShiftLaw d.toNat hq
  have h₁ := (placement_quartic_cornerCubeUnion_surfaceLaw hv hd (by omega) hprim hS).1
  have h₂ := (secondPlacement_surfaceLaw hv hq0 hqL hgrid (by omega) (by omega) hb
    hc hO hshift (by linarith : 8*(d.toNat:ℝ) ≤ 24) (by norm_num)).1
  obtain ⟨hlp,hrp⟩ := draw_support hq O (gap R w) z hz
  obtain ⟨_,ht,hplanes,hloc⟩ := h₁.1 _ hlp
  exact ⟨⟨ht,fun t j => (hplanes t j).trans (by norm_num),hloc⟩,(h₂.1 _ hrp).2⟩

end WeakExchange.FullCharge
