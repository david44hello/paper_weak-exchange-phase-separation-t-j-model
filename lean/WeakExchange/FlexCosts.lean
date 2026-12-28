-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMixCost
public import WeakExchange.FlexLabelLaw
public import WeakExchange.FlexMoments
import Mathlib

/-! # One finite sample for every exterior cost -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}
open HubbardCoexistence.Phys.Plaquette

variable [Mesh] {τ : ℝ} {Z : Region .d3 L} {g : Wave .d3 L}

def Sample.ensemble (X : Sample l τ Z g) : Ensemble .d3 L :=
  ⟨X.n, X.ν, X.raw, X.cut⟩

def costObs (W : Window) (q l : ℕ) (R μ δ τ : ℝ) (Z : Region .d3 L)
    (g : Wave .d3 L) (Y : Region .d3 L × Region .d3 L) : Observable .d3 L l τ :=
  fun v s ω => cost W q R μ δ
    (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ v Z s)
      (readWave .d3 L l τ v Z s g) ω) Y.1 Y.2

theorem costObs_integrable (W : Window) (q l : ℕ) (R μ δ τ : ℝ)
    (Z : Region .d3 L) (g : Wave .d3 L) (Y : Region .d3 L × Region .d3 L) :
    SummableLabel l τ Z g (costObs W q l R μ δ τ Z g Y) := by
  intro v s
  have ht := integrable_spinLabelWeight_scalePair_truncPair (l := l) v
    (lowExchangeRegion .d3 L l τ v Z s) (readWave .d3 L l τ v Z s g)
    (psiHot q Y.1) (psiHot_mem_Icc q Y.1) W R μ Y.2ᶜ
  refine ((ht.2.2.2.const_mul (1-δ)).add (ht.2.1.const_mul (δ/4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply,costObs,cost,scale_eq]
  ring

def ExactCosts (X : Sample l τ Z g) (W : Window) (q : ℕ) (R μ δ : ℝ) : Prop :=
  ∀ Y, X.Exact (Outside.unifSiteLaw .d3 L) (costObs W q l R μ δ τ Z g Y)

end WeakExchange.Flex
