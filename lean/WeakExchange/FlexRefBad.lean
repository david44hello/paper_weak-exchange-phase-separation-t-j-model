-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLabelSample
import Mathlib

/-! # Bad charge of the full-zone smooth reading -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette

variable [Mesh] {L : ℕ} [NeZero L] {R w : ℝ}

/-- Average the raw bad charge on Y, reading every cell of the torus. -/
def bad (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ) (f : Wave .d3 L)
    (Y : Region .d3 L) :=
  labelMean .d3 L l τ (Outside.unifSiteLaw .d3 L) Finset.univ f
    (betaObs l K τ η Finset.univ f Y)

end WeakExchange.Flex
