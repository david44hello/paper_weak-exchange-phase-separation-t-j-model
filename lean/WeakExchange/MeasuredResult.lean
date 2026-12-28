-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothAssembly
import Mathlib

/-! # The three conclusions given only hot draws and bad-charge transfer -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface SmoothCollar

/-- Both transfers concern only the bad cells. The first allows the
kinetic excess and an area loss. The second permits any fixed positive
error per volume. -/
theorem three_dimensional_of_hot_and_transfer
    (hot : HotEstimate) (href : ReferenceComparison) (hbad : BadComparison) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_smooth (measured_of_hot hot href) hbad

end WeakExchange
