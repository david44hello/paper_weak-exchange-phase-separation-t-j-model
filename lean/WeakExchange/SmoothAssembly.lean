-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotTrial
import Mathlib

/-! # From hot draws and reference defects to the smooth comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open GlueAverage SecondCrude SecondCrude.BV GluePrice JointState
open FullCharge
open Exterior (readings)
open CrudeApply (pathConst)

private lemma aperture :
    ∃ ς : ℝ, 0 < ς ∧ ς < 1 ∧ pathConst .d3 * ς ≤ 1/2 ∧
      ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 := by
  have hc := CrudeApply.three_le_pathConst .d3
  have hp : 0 < pathConst .d3 := by linarith
  refine ⟨min (1/10000) ((1/2)/pathConst .d3),by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_,?_⟩
  · exact (le_div_iff₀' hp).mp (min_le_right _ _)
  · norm_num [Dim.toNat]
    linarith only [min_le_left ((1:ℝ)/10000) ((1/2)/pathConst .d3)]

set_option maxHeartbeats 2200000 in
/-- The thresholds for the two price bounds are fixed before the
reference accuracy and the volume limit. Only the hot draws require
an additional trial construction. -/
theorem measured_of_hot (hot : HotEstimate) (href : ReferenceComparison) :
    MeasuredEstimate := by
  obtain ⟨a,c,ha,hc,harea,hempty,hhot⟩ := hot
  obtain ⟨ς,hς,hς',hpath,hshell⟩ := aperture
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨1,le_rfl,?_⟩
  intro C₂ h₂
  let ap := FirstPrice.areaRate a c ς C₂
  let ar := referenceRate ς
  let C₁ := max (max 24 (ap+ar+1)) (max (c*FirstPrice.emptyRate) (emptyRate 24))
  have h24 : 24 ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hAA : ap+ar+1 ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hfp : c*FirstPrice.emptyRate ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hfr : emptyRate 24 ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₁,by linarith,?_⟩
  intro b hb hb8 w hw
  have hw24 := h24.trans hw
  have hw8 : 8 ≤ w := by linarith
  have hw4 : 4 ≤ w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  let ζ := (1/100)/w
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz1 : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  have hzw : ζ < 1/w := div_lt_div_of_pos_right (by norm_num) hw0
  have hρ := mul_pos hς hz
  have hρ' : ς*ζ ≤ 1/2 := by
    have hzr : ζ ≤ 1/2 := by unfold ζ; rw [div_le_iff₀ hw0]; linarith
    exact (mul_le_of_le_one_left hz.le hς'.le).trans hzr
  obtain ⟨θ₀,δ₀,R₀,hθ₀,hδ₀,_,hdraw⟩ := draw_thresholds .d3 hw24 hς hς' hz hz1
  obtain ⟨θ,B,R₁,δ₁,hθ,hθle,hθ',hB,hδ₁,hhot⟩ := hhot w hw24 ς ζ hς hς' hz hz1 θ₀ hθ₀
  have ht : 0 < B := (totalBadFactor_pos .d3 hw0 (by norm_num : (0:ℝ) ≤ 24) ς ζ).trans_le hB
  have hη0 := cellsEta0_pos .d3 hw0.le hθ
  have hρs := Sec1.rhoStarConst_pos .d3
  refine ⟨ς*ζ,min (b*rhoStarConst .d3/2) (cellsEta0 .d3 w θ/2),hρ,hρ',by positivity,?_⟩
  intro η hη hη'
  obtain ⟨hηb,hηθ⟩ := le_min_iff.mp hη'
  have hηe : 2*η ≤ cellsEta0 .d3 w θ := by linarith
  obtain ⟨s₀,hs₀,hr⟩ := reference_bounds href hb hb8 hw8 hη hηb
  let Cw := max s₀ (max (FirstPrice.defectRate a c B ς w η) (fullBadRate w η ς ζ 24))
  have hcS : s₀ ≤ Cw := le_max_left _ _
  have hcw := hs₀.trans hcS
  have hwp : FirstPrice.defectRate a c B ς w η ≤ Cw := (le_max_left _ _).trans (le_max_right _ _)
  have hwr : fullBadRate w η ς ζ 24 ≤ Cw := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cw,hcw,?_⟩
  intro M _ S hS ε hε
  obtain ⟨τ,hτ,δ,hτε,hδ,hbad⟩ := hr S (hcS.trans hS) Cw
    (lt_of_lt_of_le (by positivity) hcw) ε hε
  refine ⟨τ,hτ,hτε,?_⟩
  have hfirst := FirstPrice.averaged hτ hς hpath hshell hz hw1 hzw (zero_le_one.trans h₂)
    hθ hθ' hη hηe ha hc0.le ht.le
  have hsecond := reference_area_of_scales hshell hτ hς hpath hz hw4 hzw
  obtain ⟨R₂,_,hclose⟩ := Exterior.slope_uniform .d3 hb hb8 (lt_min hδ₀ hδ₁)
  filter_upwards [hfirst,hsecond,hbad,scales .d3 hb hb8 hw4,side_eventually,
    physical_lengths hw24,eventually_ge_atTop R₀,eventually_ge_atTop R₁,
    eventually_ge_atTop R₂] with R hF hG hbR hscale hl hl' hr₀ hr₁ hr₂
  intro J m hJ hRJ hs q hq hper hsize hgeo ξ hξ
  obtain ⟨hR,hbig,hsl⟩ := hscale
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨hx,hμ,hμ',hp,hsea⟩ := hsl hJ hRJ hs
  have hμc : |R^2*m-kappaConst .d3| ≤ min δ₀ δ₁ := by
    rw [hRJ] at hr₂ ⊢
    exact hclose hJ hr₂ hs
  obtain ⟨hμ₀,hμ₁⟩ := le_min_iff.mp hμc
  have hsize' := hcw.trans hsize.1
  filter_upwards [hbR hJ hRJ hs q ⟨hcS.trans hsize.1,hsize.2⟩ hgeo,hsea,
    eventually_gt_atTop (2*q),prepare hJ hRJ hb hb8 hw0 hx hs hμ' hp hξ hδ]
      with L hbL hseaL hL hprep
  intro _ _ heven D K hk hoff p hp' h _ u f hf _ hn r _ _
  obtain ⟨hP,hlim,_,g,hg,hn',hgξ,hgδ,htg⟩ := hprep heven
  refine smooth_exterior hq hp' hτ D.divides hL heven hJ hRJ hR hw4 hl hsize' hbig
    (half_pos hξ).le hξ le_rfl hP hlim hseaL hb K u r hn hn' hgξ ?_
  intro O E γ ho ho'
  have hv := validCellParams_iff_cellParams.mpr hp'
  have hS' : outerCorners .d3 L q u r ⊆ corners .d3 L q := Finset.filter_subset _ _
  have hSc := hdraw hr₀ hθle hμ.le hμ₀ hL D.divides hsize' hl'.1 hl'.2 hper
  have hbudget := fun t => (htg t).2.2
  obtain ⟨hj,_,hstrip⟩ := hG hq hp' D.divides hper hsize' hn' u r ho ho' hbudget
  have hFF := hF hq hv D K hS' hper hsize' hL hn ho
  have hGG := reference_le hq hp' D K hw4 hR hl hsize' hτ hθ hθ' hη hηe
    hfr hwr hn' u r hj hstrip
  obtain ⟨he,hb'⟩ := hbL heven D K hk hoff p hp' g hg hn' hgδ O
  refine ⟨_,_,ap,ar,_,_,he,hb',hAA,
    hFF.trans (first_mono hR0 hq hv K hτ f O C₂ ap η hfp hwp),hGG,?_⟩
  intro z hz' t
  obtain ⟨Ξ,hu,he⟩ := trial hSc hhot hr₁ hμ₁ K hq hp' hS' ho ho' hτ hn hn' hf hg
    hc harea hempty hB z hz' t hj
  exact of_trial heven hJ hRJ hu he

end WeakExchange.SmoothCollar
