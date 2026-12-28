-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawAssembly
public import WeakExchange.FixedResult
import Mathlib

/-! # Three-dimensional implication using only the individual exterior draw -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

/-- This implication takes as hypotheses the weighted
local tests, the measured many-body gluing, and the one-body exterior
price at each draw of the snapped surface. -/
theorem three_dimensional_of_draw (ht : FixedShift.LocalTests)
    (hg : Exterior.GluingEstimate) (hd : TruncatedPair.DrawEstimate HubbardTexture.alpha0) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 := by
  obtain ⟨T,hT⟩ := Exterior.schedule_of_ratio
    (FixedShift.at_ratio FixedShift.finite_at_alpha0 ht)
  obtain ⟨P⟩ := Exterior.package_of_grid (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    hT hg (TruncatedPair.grid_of_draw hd)
  exact three_dimensional_of_sections P

end WeakExchange
