-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeArea
public import WeakExchange.AngleRead
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Crude Whitney Reading WeakExchange.Geometry CrudeApply
open GlueAverage CellSurface
open Filter Topology Absorb

variable {w ς ζ τ : ℝ}


def referenceAngle (ς : ℝ) :=
  WeakExchange.AngleMean.angleMeanConst .d3 (geometryConstant .d3 2) ς

lemma referenceAngle_nonneg (hς : 0 < ς) : 0 ≤ referenceAngle ς :=
  WeakExchange.AngleMean.angleMeanConst_nonneg .d3 (by unfold geometryConstant; positivity) hς

/-- On the second exterior all translations obey the same angle estimate.
The two random partitions and the translation of the reference wave are
averaged in the bound on the total charge. -/
theorem reference_area_of_scales
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4) (hτ : 0 < τ)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hw : 4 ≤ w) (hzw : ζ < 1/w) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      let T := gap R w
      ∀ {L q m : ℕ} [NeZero L] {g : Wave .d3 L}
        (hq : 2 ≤ q) (hp : CellParams L m l) (_hqL : q ∣ L)
        (_hper : CorrectPeriod R (ς*ζ) q) (_hs : 1000*w ≤ (q:ℝ)/R)
        (hg : nsq g = 1) (u : Sites .d3 L → Kind) (r : ℕ),
        let O := outerRegion .d3 L q u r
        let A := referenceConstant (referenceAngle ς) ς / w
        O.Nonempty → (Oᶜ).Nonempty →
        (∀ t, R^2 * kinetic .d3 Finset.univ (shift t g) + occupation .d3 Finset.univ (shift t g) ≤
          referenceDensity * vol .d3 R (Finset.univ : Region .d3 L)) →
        ∃ hj : ∀ a : Draw .d3 L q m l, (right T O a).Nonempty,
          let Q := fun z => stripPrice hp T O z ς ζ R τ hg hj
          (∀ z ∈ surfaceCubes .d3 q O, avg hq (Q z) ≤ A * ((q:ℝ)/R)^2) ∧
          avg hq (fun a t => ∑ z ∈ surfaceCubes .d3 q O, Q z a t) ≤ A * area q R O := by
  filter_upwards [reference_area (referenceAngle_nonneg hς) hτ hς hpath hζ hw hzw,
    large_scales τ (by norm_num : (2:ℝ)/5 < 9/20)
    (by norm_num : (9:ℝ)/20 < 1/2) hς hζ hzw] with R hh h
  have hR : 3 ≤ R := h.1
  have hr : 0 < R := by linarith
  rw [← FixedWeak.side_eq_ceil_rpow hr.le] at h
  obtain ⟨_,_,hl,h320,hcut,hlR,_⟩ := h
  intro l T L q m _ g hq hp hqL hper hs hg u r O A ho ho' hb
  refine hh hq hp hqL hper hs hg u r ho ho' hb ?_
  intro z _ t
  have hv := validCellParams_iff_cellParams.mpr hp
  have hS : outerCorners .d3 L q u r ⊆ corners .d3 L q := Finset.filter_subset _ _
  have hq0 : 0 < q := by omega
  have hq' := Nat.le_of_dvd (NeZero.pos L) hqL
  have hrq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hr).mp (show 1 ≤ (q:ℝ)/R by linarith)
  have hlq : 320*l ≤ q := by exact_mod_cast h320.trans hrq
  have hL : 96 * (Dim.d3.toNat*l) + 8*l + 6 < L := by
    change 96*(3*l) + 8*l + 6 < L
    have := hv.l_pos
    omega
  have hz' : ζ ≤ 1 := hzw.le.trans ((one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ w by linarith)).trans (by norm_num))
  have hzq := (mul_le_of_le_one_left hr.le hz').trans hrq
  have hzL : 1/4 * (ζ*R) + 6 < (L:ℝ) := by
    have hq10 : (10:ℝ) ≤ q := by have := hv.l_pos; exact_mod_cast (by omega : 10 ≤ q)
    linarith only [hzq,hq10,Nat.cast_le (α := ℝ) |>.mpr hq']
  have hd := cutoff_dvd hper hqL
  obtain ⟨ht,ht',_⟩ := gap_bounds (by linarith : 1 ≤ R) hw
    (by linarith [(Nat.cast_nonneg (α := ℝ) (Exterior.side R))] : (Exterior.side R:ℝ) ≤ R) hs
  have ht₀ : l ≤ T := by change l ≤ gap R w; omega
  have hgeo := second_law hv hq0 hq'
    (cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) hq0 hqL) (by omega) ht₀ ht'
    (cornerPlaneGrid_isBoxUnion .d3 hq0 hqL hS) (quarticIsBoundedShiftLaw _ hq) hr
  obtain ⟨hk,hk'⟩ := dyadicCutoff_spec hcut
  exact reading_angle hς hshell (by positivity : 0 < (q:ℝ)/R)
    hζ hz' hR (by omega : 4 ≤ l) hd hk hk' hlR hL hzL hτ
    (fun a _ x hx => (exterior hv (outerSet T O) a x).mp hx)
    (fun a _ => partition hv a.2 (by omega) _)
    (fun a _ => boxes_disjoint (outerSet T O) a hv)
    (fun a _ => boxes_size (outerSet T O) a hv) hgeo (cube q z) (embed (shift t g))

end WeakExchange.SecondCrude
