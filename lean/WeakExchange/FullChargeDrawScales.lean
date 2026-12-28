-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeDrawPrice
import Mathlib

/-! # One choice of scales before the two placements -/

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

/-- Conditions shared by the two exterior estimates. They are independent
of the region, the draw, both cell grids and the input waves. -/
structure DrawScales (d : Dim) (L q l : ℕ) [NeZero L] (R w ς ζ η μ : ℝ) (kc : ℕ) : Prop where
  spin : SpinScales d L R w ς ζ η kc
  cell : CellBounds d L R w ς ζ η μ q kc
  nonneg : 0 ≤ μ
  close : |μ-kappaConst d| ≤ 1
  narrow : ζ*w ≤ 1/100
  large : 2/ζ ≤ R
  small : η ≤ FullKeepMany.tolerance d ς ζ
  size : 2*q < L
  divides : q ∣ L
  scale : 1000*w ≤ (q:ℝ)/R
  lower : w^2 ≤ (l:ℝ)
  upper : (2*(l:ℝ)+6)*w ≤ R

/-- Thresholds for both sides. The only dyadic divisibility needed is
already implied by CorrectPeriod and q dividing the torus size. -/
theorem draw_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → η ≤ η₀ → 0 ≤ μ → |μ-kappaConst d| ≤ δ →
        2*q < L → q ∣ L → 1000*w ≤ (q:ℝ)/R →
        w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R → CorrectPeriod R (ς*ζ) q →
        DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R) := by
  obtain ⟨η₀,δ,R₀,he,hδ,hr,hd₁,hrζ,hcell⟩ := dyadic_thresholds d hw hς hs hζ hζw
  refine ⟨min η₀ (FullKeepMany.tolerance d ς ζ),δ,R₀,
    lt_min he (FullKeepMany.tolerance_pos ..),hδ,hr,?_⟩
  intro L q l _ R η μ hR hη hμ hm h2q hd hq hl hsmall hper
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη
  have hr0 : 0 < R := by linarith
  have h40 : 40*w*R ≤ q := by
    linarith only [(le_div_iff₀ hr0).mp hq,Nat.cast_nonneg (α := ℝ) q]
  obtain ⟨_,_,H,hb⟩ := hcell hR h40 h2q h₁ hm (cutoff_dvd hper hd)
  exact ⟨H,hb,hμ,hm.trans hd₁,hζw,hrζ.trans hR,h₂,h2q,hd,hq,hl,hsmall⟩

variable (D : DrawScales d L q l R w ς ζ η μ kc)

include D in
lemma DrawScales.geometry :
    5 ≤ l ∧ (l:ℝ) ≤ R ∧ 40*w*R ≤ (q:ℝ) ∧ 2*l+2 ≤ L ∧
    R ≤ L ∧ 64 ≤ w*R ∧ w*R ≤ 32*L := by
  have hr := zero_lt_one.trans_le D.spin.hR
  have hw := D.spin.hw
  have hlow : 5 ≤ l := by
    exact_mod_cast (show (5:ℝ) ≤ l by nlinarith only [D.lower,hw])
  have hl : (l:ℝ) ≤ R := by
    nlinarith only [D.upper,hw,Nat.cast_nonneg (α := ℝ) l]
  have hq := (le_div_iff₀ hr).mp D.scale
  have h40 : 40*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have hL := D.size
  have hqL : (q:ℝ) ≤ L := by exact_mod_cast (show q ≤ L by omega)
  have hwr := mul_le_mul_of_nonneg_right hw hr.le
  have hR : 5 ≤ R := (show (5:ℝ) ≤ l by exact_mod_cast hlow).trans hl
  have hh : 2*l+2 ≤ L := by
    exact_mod_cast (show 2*(l:ℝ)+2 ≤ L by linarith only [hl,h40,hqL,hwr,hR])
  exact ⟨hlow,hl,h40,hh,by linarith only [h40,hqL,hwr,hR],
    by linarith only [hR,hwr],by linarith only [h40,hqL,hwr,hR]⟩

include D in
lemma DrawScales.gap_le : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 :=
  (gap_bounds D.spin.hR (by linarith only [D.spin.hw]) D.geometry.2.1 D.scale).2.2.2.1

include D in
lemma DrawScales.nonempty (hp : CellParams L p l) (hS : S ⊆ corners d L q)
    (ho : (S.biUnion (cube q)).Nonempty) (ho' : ((S.biUnion (cube q))ᶜ).Nonempty) :
    ∀ z : Draw d L q p l, (left (S.biUnion (cube q)) z).Nonempty ∧
      (right (gap R w) (S.biUnion (cube q)) z).Nonempty := by
  obtain ⟨ht,ht',_⟩ := gap_bounds D.spin.hR (by linarith only [D.spin.hw])
    D.geometry.2.1 D.scale
  exact both_nonempty hp D.divides ht ht' hS ho ho'

end WeakExchange.FullCharge
