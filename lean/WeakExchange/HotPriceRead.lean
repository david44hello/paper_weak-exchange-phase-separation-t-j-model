-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotEnergy
import Mathlib

/-! # The same measurements determine the hot set and its price -/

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

open CrudeApply (primary primary_cell)
open WeakExchange.Geometry

set_option maxHeartbeats 800000 in
theorem first_bill_le (D : DrawScales .d3 L q l R w ς ζ θ μ (Crude.dyadicCutoff ς ζ R))
    (K : Cells .d3 L R w) (hp : CellParams L m l)
    (hf : nsq f₀ = 1) (O : Region .d3 L)
    (z : Draw .d3 L q m l) (hi : (left O z).Nonempty) (t : Sites .d3 L) (τ : ℝ) :
    let hv := validCellParams_iff_cellParams.mpr hp
    let s := primary hv O z.1 τ (embed_unit hf) hi
    let Q := qCube s R ζ ς (Crude.dyadicCutoff ς ζ R) q
    let B := badCharge s K θ q
    let V := cubeV (readMeasure (left O z) τ (CrudeApply.boxes O z.1) ↥(CrudeApply.boxes O z.1))
      s.mass K θ q (left O z) s.pair
    stripBill R q O Q B + cellBill R w ς ζ q O Q B V ≤
      FirstPrice.cost hv K O τ θ ς ζ hotRate coldRate (totalBadFactor .d3 w ς ζ 24) hf z t := by
  intro hv s Q b' v
  have hr := zero_lt_one.trans_le D.spin.hR
  have hw : 0 < w := by linarith only [D.spin.hw]
  have hV (x) : 0 ≤ v x :=
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le _ _ _ _ _ _
  obtain ⟨hl,_,_,hsize,_⟩ := D.geometry
  refine (hot_bill hr hw q O Q b' v (fun _ => qCube_nn ..) hV ς ζ).trans_eq ?_
  have hi' : (CrudeApply.inside O z.1).Nonempty := hi
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : R^2 * Q y = FirstPrice.strip hv O y ς ζ R τ f₀ z.1 :=
    congrArg (R^2 * ·) (qCube_eq s (primary_cell hv z.1 τ (embed_unit hf) hi)
      (CrudeApply.exterior hv O z.1) (Crude.dyadicCutoff ς ζ R) hl
      (CrudeApply.partition hv z.1.2 (by omega) _) D.spin.divides D.spin.hς D.spin.small ζ R q y)
  rw [he]
  unfold FirstPrice.bad FirstPrice.empty
  dsimp only
  rw [dite_eq_left hi',dite_eq_left hi']
  rfl

theorem reference_direction (D : DrawScales .d3 L q l R w ς ζ θ μ (Crude.dyadicCutoff ς ζ R))
    (K : Cells .d3 L R w) (hq : 2 ≤ q) (hp : CellParams L m l)
    (hS : S ⊆ corners .d3 L q)
    (ho : (S.biUnion (cube q)).Nonempty) (ho' : ((S.biUnion (cube q))ᶜ).Nonempty)
    (hτ : 0 < τ) (hf : nsq f₀ = 1) (hg : nsq g = 1)
    (z : Draw .d3 L q m l) (hz : 0 < (draws .d3 L hq m l).weight z) (t : Sites .d3 L) :
    let O := S.biUnion (cube q)
    let hv := validCellParams_iff_cellParams.mpr hp
    ∀ hj : ∀ u : Draw .d3 L q m l, (right (gap R w) O u).Nonempty,
    let r := primary hv (outerSet (gap R w) O) (secondSample z) τ
      (embed_unit ((shift_nsq t g).trans hg)) (hj z)
    (SpinGrid.law w).mean (sideIntegral r K (left O z) (right (gap R w) O z)
      ς μ θ (Crude.dyadicCutoff ς ζ R) l) ≤
        referenceCost hp K O τ θ ς ζ hg hj z t := by
  intro U hv hj r
  rw [referenceCost_eq hp K hg hj D]
  exact (directionCosts_le D K K hq hp hS (D.nonempty hp hS ho ho') hτ hf hg z hz t).2

end WeakExchange.SmoothCollar
