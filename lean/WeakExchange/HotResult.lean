-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotPriceRead
public import WeakExchange.MeasuredResult
import Mathlib

/-! # All hot configurations of the two-sided contour construction -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}


open GlueAverage FullCharge GluePrice JointState HotCubes CrudeApply.Strip MeasureTheory
open scoped Classical
variable {g f₀ : Wave .d3 L} {O S : Region .d3 L} {θ ς ζ μ a c B : ℝ} {h k kc : ℕ}

open CrudeApply (primary)
open WeakExchange.Geometry

private lemma add_energy {E X Y U V F G P Q D C : ℝ}
    (h : E ≤ X+Y+U+(F+G)+D+C) (hb : U+V ≤ P) (ha : F+G ≤ V+Q) :
    E ≤ X+Y+P+Q+D+C := by linarith only [h,hb,ha]

set_option maxHeartbeats 650000 in
/-- The same spin index is used for both sides, after averaging the
cost of the modified first side and the unmodified reference side.
Only the first input undergoes removal of holes. -/
theorem hot_estimate : HotEstimate := by
  refine ⟨hotRate,coldRate,le_max_left _ _,coldRate_one,coldRate_area,coldRate_empty,?_⟩
  intro w hw ς ζ hς hs hζ hζw θ₀ hθ₀
  obtain ⟨R₁,_,henergy⟩ := modified_energy
  obtain ⟨θ₁,δ,R₂,hθ₁,hδ,hR₂,hsum⟩ := ForcedFull.all_estimate .d3 hw hς hs hζ hζw
  let θ := min (min θ₀ θ₁) (rhoStarConst .d3/4)
  have hρ := Sec1.rhoStarConst_pos .d3
  have hθ : 0 < θ := by unfold θ; positivity
  have he : θ ≤ θ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hθρ : 2*θ < rhoStarConst .d3 := by
    linarith only [hρ,show θ ≤ rhoStarConst .d3/4 from min_le_right _ _]
  refine ⟨θ,totalBadFactor .d3 w ς ζ 24,max R₁ R₂,δ,hθ,
    (min_le_left _ _).trans (min_le_left _ _),hθρ,le_rfl,hδ,?_⟩
  intro L q m l h k _ R μ τ hR hμ hτ D K hq hp S hS U ho ho' f g hf hg h₁ h₂ hj z hz _ t
  have hr := zero_lt_one.trans_le D.spin.hR
  have hw0 : 0 < w := by linarith only [hw]
  have hr2 := hR₂.trans ((le_max_right _ _).trans hR)
  have hcap : μ ≤ slopeCap := by
    unfold slopeCap
    linarith only [(abs_le.mp D.close).2]
  have ht : ζ ≤ 1/100 := by nlinarith only [hw,hζ,hζw]
  have hthin : 4*ζ+1/R ≤ 1 := by
    linarith only [ht,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hr2]
  obtain ⟨hl,hlR,h40,hsize,hRL,hwR,hwL⟩ := D.geometry
  have h14 : 14*R ≤ q := by
    linarith only [hr,h40,mul_le_mul_of_nonneg_right hw hr.le]
  have h8 : 8*l ≤ q := by
    exact_mod_cast (by linarith only [hlR,h14,hr] : (8:ℝ)*l ≤ q)
  have h10 : 10*w*R + 6*l ≤ (q:ℝ) := by
    linarith only [hlR,h40,hr,mul_le_mul_of_nonneg_right hw hr.le]
  have hv := validCellParams_iff_cellParams.mpr hp
  let I := left U z
  let J := right (gap R w) U z
  let v : Sites .d3 L := shiftToSite z.1.1
  have hvq (j) : (v j).val < q := by
    unfold v shiftToSite
    rw [ZMod.val_natCast_of_lt ((z.1.1 j).isLt.trans_le (Nat.le_of_dvd (NeZero.pos L) D.divides))]
    exact (z.1.1 j).isLt
  have hn := D.nonempty hp hS ho ho'
  have hi : I.Nonempty := (hn z).1
  have sep : Separated R w I J := GlueAverage.separated hp hr D.gap_le hi (hj z)
  let BL := ExteriorBoxes.snapped hv U v z.1.2 hi
  let BR := ExteriorBoxes.snapped hv (outerSet (gap R w) U) v z.2 (hj z)
  let s := BL.side τ (embed_unit hf)
  let r := BR.side τ (embed_unit ((shift_nsq t g).trans hg))
  let kc := Crude.dyadicCutoff ς ζ R
  let Q := qCube s R ζ ς kc q
  let B := badCharge s K θ q
  let H := HotCubes.hotCubes .d3 q R U Q B
  let ν := readMeasure I τ BL.family ↥BL.family
  let V := cubeV ν s.mass K θ q I s.pair
  let F := retainedCost s K l q kc ς ζ θ μ H
  let G := sideIntegral r K I J ς μ θ kc l
  obtain ⟨⟨hts,hpl,hloc⟩,_⟩ := draw_surfaces hq hp D.divides D.spin.hR
    (by linarith only [hw]) hlR D.scale hS z hz
  have hfull := hsum ((le_max_right _ _).trans hR) he hμ D.size h40 D.lower D.upper
    D.spin.divides BL s K U H hts hpl hloc (hotCubes_subset_surfaceCubes ..)
  obtain ⟨hint,_,_,hF⟩ := hfull.2 hτ
  have hF' : (SpinGrid.law w).mean F ≤ cellBill R w ς ζ q U Q B V := hF
  have hG : (SpinGrid.law w).mean G ≤ referenceCost hp K U τ θ ς ζ hg hj z t :=
    reference_direction D K hq hp hS ho ho' hτ hf hg z hz t hj
  obtain ⟨i,hiCost⟩ := choose_spin w (fun i => (F i,G i))
  have hcost := hiCost.trans (add_le_add hF' hG)
  have hbill := first_bill_le D K hp hf U z hi t τ
  have hsg : SectorMixture r.wave := embed_mixture (shift_sector h₂ t)
  obtain ⟨Ξ,hunit,hfinal⟩ := henergy ((le_max_left _ _).trans hR) hcap h14 h8 D.divides D.size
    hv S hS v hvq z.1.2 s r D.spin K i sep hτ (embed_mixture h₁) hsg h10 ht hthin
    D.nonneg hRL hwR hwL BL.boxes BR.boxes (hint i)
  refine ⟨Ξ,hunit,?_⟩
  have hleft : surfaceEnergy .d3 R μ I s.wave = surfaceEnergy .d3 R μ I f :=
    (embed_same I f).surfaceEnergy_eq R μ (Finset.Subset.refl I)
  have hright : surfaceEnergy .d3 R μ J r.wave = surfaceEnergy .d3 R μ J (shift t g) :=
    (embed_same J (shift t g)).surfaceEnergy_eq R μ (Finset.Subset.refl J)
  unfold jointPrice
  change surfaceEnergy .d3 R μ Finset.univ Ξ ≤ surfaceEnergy .d3 R μ I f +
    surfaceEnergy .d3 R μ J (shift t g) + _ + _ + _ + _
  rw [← hleft,← hright]
  exact add_energy hfinal hbill hcost

end WeakExchange.SmoothCollar

namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface SmoothCollar

/-- The two remaining comparisons are solely about the change of readings. -/
theorem three_dimensional_of_bad_cells (href : ReferenceComparison) (hbad : BadComparison) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_hot_and_transfer hot_estimate href hbad

end WeakExchange
