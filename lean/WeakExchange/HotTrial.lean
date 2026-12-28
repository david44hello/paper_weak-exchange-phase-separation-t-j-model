-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ReferenceMatch
public import WeakExchange.SmoothExterior
import Mathlib

/-! # Trial bounds at the physical scales -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open GlueAverage SecondCrude SecondCrude.BV GluePrice JointState FullCharge
variable {g f₀ : Wave .d3 L} {O S : Region .d3 L} {θ ς ζ μ a c B : ℝ} {h k : ℕ}
open Exterior (readings)

/-- No condition on the exchange or kinetic energy of either input is
imposed in this finite-volume estimate. Only samples with at least one
hot cube require modification. -/
def HotAt (w ς ζ θ a c B R₀ δ : ℝ) : Prop :=
  ∀ {L q m l h k : ℕ} [NeZero L] {R μ τ : ℝ},
    R₀ ≤ R → |μ - kappaConst .d3| ≤ δ → 0 < τ →
    DrawScales .d3 L q l R w ς ζ θ μ (Crude.dyadicCutoff ς ζ R) →
    ∀ (K : Cells .d3 L R w) (hq : 2 ≤ q) (hp : CellParams L m l),
    ∀ S : Region .d3 L, S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    O.Nonempty → (Oᶜ).Nonempty →
    ∀ (f g : Wave .d3 L) (hf : nsq f = 1) (hg : nsq g = 1),
    sector .d3 L h f → sector .d3 L k g →
    ∀ (hj : ∀ z : Draw .d3 L q m l, (right (gap R w) O z).Nonempty),
    ∀ z : Draw .d3 L q m l, 0 < (draws .d3 L hq m l).weight z →
      Hot hp K O τ θ ς ζ hf z → ∀ t,
        TrialBound hp K O μ τ θ ς ζ a c B hf hg hj z t

def HotEstimate : Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ totalAreaFactor .d3 24 ≤ c ∧
    FullKeepMany.shellFactor .d3 24 ≤ c ∧
    ∀ w : ℝ, 24 ≤ w → ∀ ς ζ : ℝ, 0 < ς → ς < 1 → 0 < ζ → ζ*w ≤ 1/100 →
      ∀ θ₀ : ℝ, 0 < θ₀ → ∃ θ B R₀ δ : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ 2*θ < rhoStarConst .d3 ∧
        totalBadFactor .d3 w ς ζ 24 ≤ B ∧ 0 < δ ∧ HotAt w ς ζ θ a c B R₀ δ

theorem trial (D : DrawScales .d3 L q l R w ς ζ θ μ (Crude.dyadicCutoff ς ζ R))
    {R₀ δ : ℝ} (hh : HotAt w ς ζ θ a c B R₀ δ)
    (hr : R₀ ≤ R) (hd : |μ - kappaConst .d3| ≤ δ)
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
    TrialBound hp K O μ τ θ ς ζ a c B hf hg hj z t := by
  intro O hj
  by_cases hit : Hot hp K O τ θ ς ζ hf z
  · exact hh hr hd hτ D K hq hp S hS ho ho' f₀ g hf hg h₁ h₂ hj z hz hit t
  · exact cold D K hq hp hS ho ho' hτ hf hg h₁ h₂ hc ha he hb z hz t hj hit

lemma physical_lengths (hw : 24 ≤ w) :
    ∀ᶠ R : ℝ in atTop, w^2 ≤ (Exterior.side R:ℝ) ∧ (2*(Exterior.side R:ℝ)+6)*w ≤ R := by
  have hw' : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ), Exterior.root_grows.eventually_ge_atTop (w^2)]
    with R hr ht
  let t := Exterior.root R
  have ht1 : 1 ≤ t := by unfold t; nlinarith
  have h1 : 1 ≤ t^9 := one_le_pow₀ ht1
  obtain ⟨hlo,hhi⟩ := Exterior.ceil_bounds ht1 9
  change (Exterior.side R:ℝ) ≤ 2*t^9 at hhi
  have ht9 : t ≤ t^9 := by simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  refine ⟨ht.trans (ht9.trans hlo),?_⟩
  have ht10 : 10*w ≤ t := by unfold t; nlinarith
  calc
    _ ≤ 10*t^9*w := mul_le_mul_of_nonneg_right (by linarith only [hhi,h1]) hw'.le
    _ = t^9*(10*w) := by ring
    _ ≤ t^9*t := mul_le_mul_of_nonneg_left ht10 (by linarith)
    _ = t^10 := by ring
    _ ≤ t^20 := Exterior.power_drop ht1 (by decide)
    _ = R := Exterior.root_pow hr

end WeakExchange.SmoothCollar
