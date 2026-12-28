-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexRaw
public import WeakExchange.FlexWall
public import WeakExchange.Outside
import Mathlib

/-! # The one-body estimate at one translation of a rectangular partition -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder
open WeakExchange.Outside

variable [Mesh]

def SpinLabelOneBodyFixedShift (L l : ℕ) [NeZero L] (W : Window) (R δ' C_II r L_ϕ : ℝ) : Prop :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1)
    (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
    (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
    (∫ ω, spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ
      ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
    (1 + C_II * δ') * weightedKinetic .d3 R ϕ g +
      C_II * δ' * (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
      C_II * δ' * occupation .d3 (thicken .d3 r A) g

end WeakExchange.Flex
