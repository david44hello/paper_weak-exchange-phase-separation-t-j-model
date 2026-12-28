-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothRates
public import WeakExchange.FullChargeDrawTrial
import Mathlib

/-! # An actual joined trial when no surface cube is hot -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open GlueAverage SecondCrude SecondCrude.BV GluePrice JointState FullCharge
variable {g f₀ : Wave .d3 L} {O S : Region .d3 L} {θ ς ζ μ a c B : ℝ} {h k : ℕ}

def Hot (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ θ ς ζ : ℝ) (hf : nsq f₀ = 1) (z : Draw .d3 L q m l) : Prop :=
  let hv := validCellParams_iff_cellParams.mpr hp
  ∃ t ∈ surfaceCubes .d3 q O, ((q:ℝ)/R)^2 <
    FirstPrice.strip hv O t ς ζ R τ f₀ z.1 + FirstPrice.bad hv K O τ θ hf t z.1

def TrialBound (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (μ τ θ ς ζ a c B : ℝ) (hf : nsq f₀ = 1) (hg : nsq g = 1)
    (hj : ∀ z : Draw .d3 L q m l, (right (gap R w) O z).Nonempty)
    (z : Draw .d3 L q m l) (t : Sites .d3 L) : Prop :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let F := FirstPrice.cost hv K O τ θ ς ζ a c B hf
  let G := referenceCost hp K O τ θ ς ζ hg hj
  ∃ Ξ : Trial .d3 L, nsq Ξ = 1 ∧ surfaceEnergy .d3 R μ Finset.univ Ξ ≤
    jointPrice R μ (left O z) (right (gap R w) O z) f₀ (shift t g) (F z t) (G z t)

lemma referenceCost_eq (hp : CellParams L m l) (K : Cells .d3 L R w)
    (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty)
    (D : DrawScales .d3 L q l R w ς ζ θ μ (Crude.dyadicCutoff ς ζ R))
    (z : Draw .d3 L q m l) (t : Sites .d3 L) (τ : ℝ) :
    let hv := validCellParams_iff_cellParams.mpr hp
    referenceCost hp K O τ θ ς ζ hg hj z t =
      ∑ y ∈ surfaceCubes .d3 q O,
        drawCubePrice hv K (Geometry.outerSet (gap R w) O) (secondSample z) τ ς ζ θ
          (Crude.dyadicCutoff ς ζ R) ((shift_nsq t g).trans hg) (hj z) y := by
  intro hv
  obtain ⟨hl,_,_,hsize,_⟩ := D.geometry
  unfold referenceCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [stripPrice_eq hp hg hj hl (by omega) D.spin.divides D.spin.hς D.spin.small y τ]
  rfl

theorem cold_cube (hp : CellParams L m l) (K : Cells .d3 L R w)
    (_hR : 0 < R) (hw : 0 < w) (hf : nsq f₀ = 1)
    (hc : 1 ≤ c) (ha : totalAreaFactor .d3 24 ≤ c)
    (he : FullKeepMany.shellFactor .d3 24 ≤ c) (hb : totalBadFactor .d3 w ς ζ 24 ≤ B)
    (z : Draw .d3 L q m l) (hi : (left O z).Nonempty)
    (h : ¬ Hot hp K O τ θ ς ζ hf z) (y : Sites .d3 L) (hy : y ∈ surfaceCubes .d3 q O) :
    let hv := validCellParams_iff_cellParams.mpr hp
    drawCubePrice hv K O z.1 τ ς ζ θ (Crude.dyadicCutoff ς ζ R) hf hi y ≤
      FirstPrice.charge ((q:ℝ)/R) w a c B
        (FirstPrice.strip hv O y ς ζ R τ f₀ z.1)
        (FirstPrice.bad hv K O τ θ hf y z.1) (FirstPrice.empty hv K O τ θ hf y z.1) := by
  intro hv
  let Q := FirstPrice.strip hv O y ς ζ R τ f₀ z.1
  let b' := FirstPrice.bad hv K O τ θ hf y z.1
  let v := FirstPrice.empty hv K O τ θ hf y z.1
  have hcold : ¬ ((q:ℝ)/R)^2 < Q+b' := fun hh => h ⟨y,hy,hh⟩
  have hQ : 0 ≤ Q := CrudeApply.price_nn hv _
  have hB : 0 ≤ b' := FirstPrice.bad_nonneg ..
  have hi' : (CrudeApply.inside O z.1).Nonempty := hi
  have hV : 0 ≤ v := by
    unfold v FirstPrice.empty
    dsimp only
    rw [dite_eq_left hi']
    exact HotCubes.cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le _ _ _ _ _ _
  have hcost : drawCubePrice hv K O z.1 τ ς ζ θ (Crude.dyadicCutoff ς ζ R) hf hi y =
      Q + (totalAreaFactor .d3 24 / w * ((q:ℝ)/R)^2 +
        FullKeepMany.shellFactor .d3 24 * v + totalBadFactor .d3 w ς ζ 24 * b') := by
    unfold v b' FirstPrice.empty FirstPrice.bad
    dsimp only
    rw [dite_eq_left hi',dite_eq_left hi']
    rfl
  rw [hcost,FirstPrice.charge,ite_eq_right hcold]
  change _ ≤ c*Q+B*b'+c*v+c/w*((q:ℝ)/R)^2
  linarith only [le_mul_of_one_le_left hQ hc, mul_le_mul_of_nonneg_right he hV,
    mul_le_mul_of_nonneg_right hb hB,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hw.le) (sq_nonneg ((q:ℝ)/R))]

theorem cold (D : DrawScales .d3 L q l R w ς ζ θ μ (Crude.dyadicCutoff ς ζ R))
    (K : Cells .d3 L R w) (hq : 2 ≤ q) (hp : CellParams L m l)
    (hS : S ⊆ corners .d3 L q)
    (ho : (S.biUnion (cube q)).Nonempty) (ho' : ((S.biUnion (cube q))ᶜ).Nonempty)
    (hτ : 0 < τ) (hf : nsq f₀ = 1) (hg : nsq g = 1)
    (h₁ : sector .d3 L h f₀) (h₂ : sector .d3 L k g)
    (hc : 1 ≤ c) (ha : totalAreaFactor .d3 24 ≤ c)
    (he : FullKeepMany.shellFactor .d3 24 ≤ c) (hb : totalBadFactor .d3 w ς ζ 24 ≤ B)
    (z : Draw .d3 L q m l) (hz : 0 < (draws .d3 L hq m l).weight z) (t : Sites .d3 L) :
    let O := S.biUnion (cube q)
    ∀ hj : ∀ x : Draw .d3 L q m l, (right (gap R w) O x).Nonempty,
    ¬ Hot hp K O τ θ ς ζ hf z → TrialBound hp K O μ τ θ ς ζ a c B hf hg hj z t := by
  intro U hj h
  obtain ⟨Ξ,_,hn,_,_,hE⟩ := draw_trial D K K hq hp hS ho ho' hτ hf hg h₁ h₂ z hz t
  refine ⟨Ξ,hn,hE.trans ?_⟩
  unfold jointPrice
  rw [referenceCost_eq hp K hg hj D,Finset.sum_add_distrib,add_assoc _ (FirstPrice.cost ..)]
  refine add_le_add (add_le_add (add_le_add le_rfl (add_le_add ?_ le_rfl)) le_rfl) le_rfl
  exact Finset.sum_le_sum fun y hy => cold_cube hp K (zero_lt_one.trans_le D.spin.hR)
    (by linarith only [D.spin.hw]) hf hc ha he hb z (D.nonempty hp hS ho ho' z).1 h y hy

end WeakExchange.SmoothCollar
