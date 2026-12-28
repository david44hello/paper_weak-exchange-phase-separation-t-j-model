-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FirstKinetic
public import WeakExchange.GlueAveragePrepare
import Mathlib

/-! # The first-side area price for the complete smooth reading -/

@[expose] public section
noncomputable section
namespace WeakExchange.FirstPrice
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb GluePrice JointState HotCubes MeasureTheory Filter
open scoped Classical

open ReadingMatch CrudeApply WeakExchange.Geometry
variable {L q m l : ℕ} [NeZero L] {R w η η' τ ς ζ : ℝ} {f : Wave .d3 L}
  {O : Region .d3 L} {z : Sites .d3 L}


variable {a c b C₂ : ℝ}

def cost (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (O : Region .d3 L) (τ η' ς ζ a c b : ℝ) (hu : nsq f = 1)
    (e : GlueAverage.Draw .d3 L q m l) (_ : Sites .d3 L) :=
  ∑ z ∈ surfaceCubes .d3 q O, charge ((q:ℝ)/R) w a c b
    (strip hp O z ς ζ R τ f e.1) (bad hp K O τ η' hu z e.1) (empty hp K O τ η' hu z e.1)

lemma cost_eq (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (hq : 2 ≤ q)
    (O : Region .d3 L) (τ η' ς ζ a c b : ℝ) (hu : nsq f = 1) :
    GlueAverage.avg hq (cost hp K O τ η' ς ζ a c b hu) =
      ∑ z ∈ surfaceCubes .d3 q O, (law L hq m l).mean fun i =>
        charge ((q:ℝ)/R) w a c b (strip hp O z ς ζ R τ f i)
          (bad hp K O τ η' hu z i) (empty hp K O τ η' hu z i) := by
  unfold GlueAverage.avg cost GlueAverage.draws law CrudeApply.draw
  simp only [Law.mean_const]
  rw [Law.mean_withUniform]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card (PartSample Dim.d3.toNat L m l):ℝ) ≠ 0)]
  rw [Law.mean_sum]

def areaRate (a c ς C₂ : ℝ) := area a c (kineticRate ς C₂)
def defectRate (a c b ς w η : ℝ) :=
  excess a c b (28*coefficient ς) (badRate w η) (w^2 * badRate w η) shellCap

set_option maxHeartbeats 850000 in
/-- A single coefficient independent of the width controls the empty
volume. Both high kinetic energy and the bad trace are truncated at cube
volume before summation. The observables here are smooth readings of the
random partition used in the trial. -/
theorem averaged (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 1 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂)
    (he : 0 < η') (he' : 2*η' < rhoStarConst .d3)
    (hη : 0 < η) (hη' : 2*η ≤ cellsEta0 .d3 w η')
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      ∀ {L q m : ℕ} [NeZero L] {S : Region .d3 L} {f : Wave .d3 L}
        (hq : 2 ≤ q) (hp : ValidCellParams L m l) (_D : Grid .d3 L q)
        (K : Cells .d3 L R w),
        S ⊆ corners .d3 L q → CorrectPeriod R (ς*ζ) q →
        1000*w ≤ (q:ℝ)/R → 2*q < L → ∀ hu : nsq f = 1,
        let O := S.biUnion (cube q)
        O.Nonempty →
        GlueAverage.avg hq (cost hp K O τ η' ς ζ a c b hu) ≤
          GlueAverage.firstPrice q R w (areaRate a c ς C₂) (c*emptyRate)
            (defectRate a c b ς w η) O (smoothPartEmpty hp hτ q K η f)
            (stateGamma .d3 R C₂ q (smoothPartBeta hp hτ q K η f) f) := by
  filter_upwards [strip_mean hτ hς hpath hshell hz hw hzw h₂,
    GlueAverage.side_eventually,eventually_ge_atTop (2:ℝ)] with R hqmean hl hR
  intro l L q m _ S f hq hp D K hS hper hs hL hu O ho
  have hr : 0 < R := by linarith
  have h40 : 40*w*R ≤ q := by
    linarith only [(le_div_iff₀ hr).mp hs, mul_pos (zero_lt_one.trans_le hw) hr]
  rw [cost_eq]
  unfold GlueAverage.firstPrice
  refine Finset.sum_le_sum fun z hzs => ?_
  have hz' := (Finset.mem_filter.mp hzs).1
  obtain ⟨hB,hV,hcap⟩ := shell_means hp D K hq hw hR hL h40 hl hS hτ he he' hη hη' hu hz'
  have hQ := hqmean hq hp D hS hz' hper (by linarith) hu ho
  have hv := smooth_empty_nonneg hp hτ q K η f z hr
  have hβ := smoothPartBeta_nonneg hp hτ q K η f z
  have hX : 0 ≤ surplus R C₂ q f z := le_max_left _ _
  have hh := mean_charge (law L hq m l) (by positivity : 0 < (q:ℝ)/R)
    (zero_lt_one.trans_le hw) ha hc hb (kineticRate_nonneg hς h₂)
    (by norm_num [emptyRate] : 0 ≤ emptyRate) shellCap_pos hv hβ hX
    (fun i _ => price_nn hp i) (fun i _ => bad_nonneg hp K O τ η' hu z i) hcap hQ hB hV
  simp only [stateGamma,hu,mul_one]
  exact hh

end WeakExchange.FirstPrice
