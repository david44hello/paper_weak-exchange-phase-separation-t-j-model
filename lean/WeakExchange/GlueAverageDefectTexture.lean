-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectGlobal
public import WeakExchange.TextureTest
import Mathlib

/-! # The proved fixed-shift input on the balanced scale -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

theorem fixed_input :
    ∃ α : ℝ, 1-thetaVal .d3 ≤ α ∧ α ≤ 1 ∧ Exterior.FixedAtRatio α :=
  ⟨HubbardTexture.alpha0,by norm_num [thetaVal,HubbardTexture.alpha0],
    by norm_num [HubbardTexture.alpha0],Texture.fixed_at_ratio⟩

end WeakExchange.GlueAverage.Defect
