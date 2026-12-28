-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeSide
public import WeakExchange.GlueAverageMarginal
import Mathlib

/-! # Both marginals of the same measured gluing -/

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

open HubbardCoexistence.Phys MeasureTheory

variable {Y O O' : Region d L} {f g : Wave d L}

def sideBudget (s : Side I τ P ι κ) (K : Cells d L R w) (O : Region d L)
    (ς ζ η A : ℝ) (q kc : ℕ) :=
  R^2 * (∫ ω, s.strip R ζ ς kc ω ∂readMeasure I τ P ι) +
    ∑ t ∈ surfaceCubes d q O, cubePrice s K q η ς ζ A t

/-- The two components of the actual measured marginal construction,
with the orientation of the layer kept fixed on the second side. -/
theorem costs_le (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (B : ExteriorBoxes l I) (B' : ExteriorBoxes l Y)
    (hf : nsq f = 1) (hg : nsq g = 1) (sep : Separated R w I Y)
    (hb : CellBounds d L R w ς ζ η μ q kc)
    (hτ : 0 < τ) (hμ : 0 ≤ μ) (hm : |μ-kappaConst d| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ FullKeepMany.tolerance d ς ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (hq : 40*w*R ≤ (q:ℝ))
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ht : ThickBoxes d q Iᶜ) (ht' : ThickBoxes d q Yᶜ)
    (hp : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (hp' : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d Y (cube q t) j).card:ℝ) ≤ A)
    (hloc : ExceptionMap.Localized R w q O I) (hloc' : ExceptionMap.Localized R w q O' Y) :
    let c := fun i => GlueAverage.costs H K K' B B' τ μ hf hg (SpinGrid.spin_unit w i) sep
    (SpinGrid.law w).mean (fun i => (c i).1) ≤
      sideBudget (B.side τ (GlueAverage.embed_unit hf)) K O ς ζ η A q kc ∧
    (SpinGrid.law w).mean (fun i => (c i).2) ≤
      sideBudget (B'.side τ (GlueAverage.embed_unit hg)) K' O' ς ζ η A q kc := by
  intro c
  let s := B.side τ (GlueAverage.embed_unit hf)
  let r := B'.side τ (GlueAverage.embed_unit hg)
  have hgap := SpinScales.gap_of_separated s r sep
  have hw : 0 < w := by linarith only [H.hw]
  have hD : deepSites R w ζ I ⊆ layer I Y := deep_layer hw hgap
  have hD' : deepSites R w ζ Y ⊆ layer I Y := by
    rw [layer_comm]
    exact deep_layer hw hgap.symm
  exact ⟨mean_integral_cost_le B s K H hb hτ hμ hm hζw hRζ hη h2q hd hq hl hsmall
      ht hp hloc hD Finset.inter_subset_left,
    mean_integral_cost_le B' r K' H hb hτ hμ hm hζw hRζ hη h2q hd hq hl hsmall
      ht' hp' hloc' hD' Finset.inter_subset_right⟩

end WeakExchange.FullCharge
