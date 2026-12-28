-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeMarginal
import Mathlib

/-! # Section 13.2. Integrated many-body cost on one exterior

* `full_localCost_sum_le` gives the full-cell count and surface forms for each reading.
* `mean_readingCost_le` integrates the full contribution alone.
* `mean_integral_cost_le` adds the nonfull contribution for given cell bounds.
* `costs_le` applies this estimate to both components of `GlueAverage.costs`.
* `exterior_cost` supplies the cell thresholds, and `exterior_cost_d3` also
  supplies the spin scales for the dyadic cutoff.

All direction averages use one grid index across the entire sum. The strip
is integrated once, and the remaining terms are summed on surface cubes.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open MeasureTheory

/-- A single choice of thresholds controls the total signed price, with
the actual nonfull cutoff. The area and empty-shell coefficients are fixed
before w. Only the bad coefficient depends on w and the spin scales. -/
theorem exterior_cost (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l kc : ℕ} [NeZero L] {R η μ τ A : ℝ},
        R₀ ≤ R → η ≤ η₀ → 0 ≤ μ → |μ-kappaConst d| ≤ δ → 0 < τ →
        2*q < L → q ∣ L → 40*w*R ≤ (q:ℝ) → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        SpinScales d L R w ς ζ η kc →
        ∀ {I : Region d L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
          (B : ExteriorBoxes l I) (s : Side I τ B.family ι κ)
          (K : Cells d L R w) (O J J' : Region d L),
          ThickBoxes d q Iᶜ →
          (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) →
          ExceptionMap.Localized R w q O I →
          deepSites R w ζ I ⊆ layer J J' → layer J J' ⊆ Iᶜ →
          let ν := readMeasure I τ B.family ι
          (SpinGrid.law w).mean (fun i =>
            ∫ ω, s.cost J J' R w ς μ (freeRate d l) kc (SpinGrid.spin w i)
              (s.nonfull K η) (s.mNonfull K η) ω ∂ν) ≤
            R^2 * (∫ ω, s.strip R ζ ς kc ω ∂ν) +
              ∑ t ∈ surfaceCubes d q O,
                (totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) +
                  FullKeepMany.shellFactor d A * cubeV ν s.mass K η q I s.pair t +
                  totalBadFactor d w ς ζ A * cubeB ν s.mass K η q I s.pair t) := by
  obtain ⟨η₀,δ,R₀,he,hδ,hr,_,hd₁,hrζ,hcell⟩ := cell_thresholds d hw hς hs hζ hζw
  refine ⟨min η₀ (FullKeepMany.tolerance d ς ζ),δ,R₀,
    lt_min he (FullKeepMany.tolerance_pos ..),hδ,hr,?_⟩
  intro L q l kc _ R η μ τ A hR hη hμ hm hτ h2q hd hq hl hsmall H
    I ι κ _ _ _ B s K O J J' ht hp hloc hD he' ν
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη
  exact mean_integral_cost_le B s K H (hcell hR hq h2q h₁ hm H) hτ hμ (hm.trans hd₁)
    hζw (hrζ.trans hR) h₂ h2q hd hq hl hsmall ht hp hloc hD he'

/-- In three dimensions the dyadic cutoff reduces the spin conditions
to divisibility. Here the cube area is explicitly the square of q/R. -/
theorem exterior_cost_d3 (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ τ A : ℝ},
        R₀ ≤ R → η ≤ η₀ → 0 ≤ μ → |μ-kappaConst .d3| ≤ δ → 0 < τ →
        2*q < L → q ∣ L → 40*w*R ≤ (q:ℝ) → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        2^Crude.dyadicCutoff ς ζ R ∣ L →
        ∀ {I : Region .d3 L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
          (B : ExteriorBoxes l I) (s : Side I τ B.family ι κ)
          (K : Cells .d3 L R w) (O J J' : Region .d3 L),
          ThickBoxes .d3 q Iᶜ →
          (∀ t : Sites .d3 L, ∀ j : Fin Dim.d3.toNat, ((planes .d3 I (cube q t) j).card:ℝ) ≤ A) →
          ExceptionMap.Localized R w q O I →
          deepSites R w ζ I ⊆ layer J J' → layer J J' ⊆ Iᶜ →
          let ν := readMeasure I τ B.family ι
          let kc := Crude.dyadicCutoff ς ζ R
          (SpinGrid.law w).mean (fun i =>
            ∫ ω, s.cost J J' R w ς μ (freeRate .d3 l) kc (SpinGrid.spin w i)
              (s.nonfull K η) (s.mNonfull K η) ω ∂ν) ≤
            R^2 * (∫ ω, s.strip R ζ ς kc ω ∂ν) +
              ∑ t ∈ surfaceCubes .d3 q O,
                (totalAreaFactor .d3 A / w * ((q:ℝ)/R)^2 +
                  FullKeepMany.shellFactor .d3 A * cubeV ν s.mass K η q I s.pair t +
                  totalBadFactor .d3 w ς ζ A * cubeB ν s.mass K η q I s.pair t) := by
  obtain ⟨η₀,δ,R₀,he,hδ,hr,hd₁,hrζ,hcell⟩ := dyadic_thresholds .d3 hw hς hs hζ hζw
  refine ⟨min η₀ (FullKeepMany.tolerance .d3 ς ζ),δ,R₀,
    lt_min he (FullKeepMany.tolerance_pos ..),hδ,hr,?_⟩
  intro L q l _ R η μ τ A hR hη hμ hm hτ h2q hd hq hl hsmall hdiv
    I ι κ _ _ _ B s K O J J' ht hp hloc hD he' ν kc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη
  obtain ⟨_,_,H,hb⟩ := hcell hR hq h2q h₁ hm hdiv
  exact mean_integral_cost_le B s K H hb hτ hμ (hm.trans hd₁) hζw
    (hrζ.trans hR) h₂ h2q hd hq hl hsmall ht hp hloc hD he'

end WeakExchange.FullCharge
