-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeDrawScales
import Mathlib

/-! # Direction costs of the same positive draw -/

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

/-- The two direction means in the snapped construction are bounded
simultaneously on a single draw and translation. Only the second
partition and the translated reference wave enter the second reading. -/
theorem directionCosts_le (D : DrawScales d L q l R w ς ζ η μ kc)
    (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L p l)
    (hS : S ⊆ corners d L q)
    (hi : ∀ z : Draw d L q p l, (left (S.biUnion (cube q)) z).Nonempty ∧
      (right (gap R w) (S.biUnion (cube q)) z).Nonempty)
    (hτ : 0 < τ) (hf : nsq f = 1) (hg : nsq g = 1)
    (z : Draw d L q p l) (hz : 0 < (draws d L hq p l).weight z) (t : Sites d L) :
    let O := S.biUnion (cube q)
    let hv := validCellParams_iff_cellParams.mpr hp
    let c := directionCosts D.spin K K' hp O hi D.gap_le τ μ hf hg z t
    c.1 ≤ ∑ b ∈ surfaceCubes d q O, drawCubePrice hv K O z.1 τ ς ζ η kc hf (hi z).1 b ∧
    c.2 ≤ ∑ b ∈ surfaceCubes d q O,
      drawCubePrice hv K' (outerSet (gap R w) O) (secondSample z) τ ς ζ η kc
        ((shift_nsq t g).trans hg) (hi z).2 b := by
  intro O hv c
  obtain ⟨hl,hlR,h40,hsize,_⟩ := D.geometry
  have hL : 2*l ≤ L := by omega
  obtain ⟨⟨ht,hpl,hloc⟩,⟨ht',hpl',hloc'⟩⟩ :=
    draw_surfaces hq hp D.divides D.spin.hR (by linarith only [D.spin.hw]) hlR D.scale hS z hz
  let v : Sites d L := shiftToSite z.1.1
  let B := ExteriorBoxes.snapped hv O v z.1.2 (hi z).1
  let B' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 (hi z).2
  have sep := GlueAverage.separated hp (zero_lt_one.trans_le D.spin.hR) D.gap_le
    (hi z).1 (hi z).2
  have hg' := (shift_nsq t g).trans hg
  obtain ⟨ha,hb⟩ := costs_le D.spin K K' B B' hf hg' sep D.cell hτ D.nonneg D.close
    D.narrow D.large D.small D.size D.divides h40 D.lower D.upper ht ht' hpl hpl' hloc hloc'
  have hleft := sideBudget_le_draw hv K D.spin hτ D.divides hl hL O z.1 hf (hi z).1 hloc
  have hright := sideBudget_le_draw hv K' D.spin hτ D.divides hl hL
    (outerSet (gap R w) O) (secondSample z) hg' (hi z).2 hloc'
  exact ⟨ha.trans hleft,hb.trans hright⟩

end WeakExchange.FullCharge
