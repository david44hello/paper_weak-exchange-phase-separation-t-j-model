-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeDrawCosts
import Mathlib

/-! # A single trial state before placement averaging -/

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

/-- One common direction yields one sector mixture with both prescribed
marginals. The site t translating the reference wave is arbitrary and
independent of the shift shared by the two snapped regions. -/
theorem draw_trial (D : DrawScales d L q l R w ς ζ η μ kc)
    (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L p l)
    (hS : S ⊆ corners d L q)
    (ho : (S.biUnion (cube q)).Nonempty) (ho' : ((S.biUnion (cube q))ᶜ).Nonempty)
    (hτ : 0 < τ) (hf : nsq f = 1) (hg : nsq g = 1)
    (h₁ : sector d L h f) (h₂ : sector d L k g)
    (z : Draw d L q p l) (hz : 0 < (draws d L hq p l).weight z) (t : Sites d L) :
    let O := S.biUnion (cube q)
    let hv := validCellParams_iff_cellParams.mpr hp
    let hi := D.nonempty hp hS ho ho' z
    let I := left O z
    let Y := right (gap R w) O z
    ∃ Ξ : Trial d L, SectorMixture Ξ ∧ nsq Ξ = 1 ∧
      complexReduced I Ξ = complexReduced I (GlueAverage.embed f) ∧
      complexReduced Y Ξ = complexReduced Y (GlueAverage.embed (shift t g)) ∧
      surfaceEnergy d R μ Finset.univ Ξ ≤
        surfaceEnergy d R μ I f + surfaceEnergy d R μ Y (shift t g) +
          (∑ b ∈ surfaceCubes d q O,
            (drawCubePrice hv K O z.1 τ ς ζ η kc hf hi.1 b +
              drawCubePrice hv K' (outerSet (gap R w) O) (secondSample z) τ ς ζ η kc
                ((shift_nsq t g).trans hg) hi.2 b)) +
          bulkError R μ I Y +
          (exchangeDensity d.toNat / (2*d.toReal) *
            ((boundary d L I).card + ((boundary d L Y).card:ℝ))) / R^d.toNat := by
  intro O hv hi I Y
  have hne := D.nonempty hp hS ho ho'
  obtain ⟨_,_,_,hsize,hRL,hwR,hwL⟩ := D.geometry
  obtain ⟨ha,hb⟩ := directionCosts_le D K K' hq hp hS hne hτ hf hg z hz t
  obtain ⟨Ξ,hsec,hn,hI,hY,hE⟩ := direction_trial D.spin K K' hp O hne D.gap_le
    hf hg hsize hτ h₁ h₂ D.nonneg hRL hwR hwL z t
  refine ⟨Ξ,hsec,hn,hI,hY,hE.trans ?_⟩
  unfold jointPrice
  rw [Finset.sum_add_distrib]
  exact add_le_add (add_le_add
    ((add_le_add (add_le_add le_rfl ha) hb).trans_eq (add_assoc _ _ _)) le_rfl) le_rfl

end WeakExchange.FullCharge
