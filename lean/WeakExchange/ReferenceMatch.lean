-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ColdTrial
public import WeakExchange.GlueAverageDefectFractions
public import WeakExchange.SecondCrudeBVEmptyArea
import Mathlib

/-! # The reference readout needs only transfer of the bad fraction -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open GlueAverage SecondCrude SecondCrude.BV
open Exterior (readings)

/-- Comparison on the translated reference wave. The smooth exchange
resolution can depend on the bound for the ratio of the grid length to R.
Both resolutions are chosen after the accuracy goal. Only a one-sided
bound up to an arbitrarily small volume error is needed. -/
def ReferenceComparison : Prop :=
  ∀ b w η : ℝ, 0 < b → b < 1/8 → 8 ≤ w → 0 < η → η ≤ b*rhoStarConst .d3/2 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ e : ℝ, 0 < e → e ≤ η₀ →
    ∃ s₀ : ℝ, 1000*w ≤ s₀ ∧ ∀ S : ℝ, s₀ ≤ S → ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ, 0 < A ∧ ∀ r₀ : ℝ, 0 < r₀ → ∀ δ : ℝ, 0 < δ →
    ∃ (r τ : ℝ) (hτ : 0 < τ), 0 < r ∧ r ≤ r₀ ∧ τ ≤ δ ∧
    ∀ᶠ R : ℝ in atTop, ∀ {J μ : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
    Supports (energy .d3 J) (cutoff .d3 J (8*b)) μ →
    ∀ q : ℕ, (q:ℝ)/R ∈ Set.Icc s₀ S → Exterior.Geometry R w q (Exterior.side R) (readings R) →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
    ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (m : ℕ) (hp : CellParams L m (Exterior.side R)),
    ∀ g : Wave .d3 L, sector .d3 L (count .d3 J b L) g → nsq g = 1 →
    surfaceEnergy .d3 R (R^2*μ) Finset.univ g ≤
      (-pL .d3 J μ L + 1)*vol .d3 R (Finset.univ : Region .d3 L) →
    ∀ z ∈ corners .d3 L q,
      badFraction (validCellParams_iff_cellParams.mpr hp) hτ q K η g z ≤
        A * Defect.badFraction q (Exterior.side R) (readings R) K r e g z + ε

set_option maxHeartbeats 850000 in
theorem reference_bounds (hmatch : ReferenceComparison)
    (hb : 0 < b) (hb8 : b < 1/8) (hw : 8 ≤ w) (he : 0 < η)
    (heb : η ≤ b*rhoStarConst .d3/2) :
    ∃ s₀ : ℝ, 1000*w ≤ s₀ ∧ ∀ S : ℝ, s₀ ≤ S → ∀ Cw : ℝ, 0 < Cw →
    ∀ ε : ℝ, 0 < ε → ∃ (τ : ℝ) (hτ : 0 < τ) (δ : ℝ), τ ≤ ε ∧ 0 < δ ∧
    ∀ᶠ R : ℝ in atTop, ∀ {J μ : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
    Supports (energy .d3 J) (cutoff .d3 J (8*b)) μ →
    ∀ q : ℕ, (q:ℝ)/R ∈ Set.Icc s₀ S → Exterior.Geometry R w q (Exterior.side R) (readings R) →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
    ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (m : ℕ) (hp : CellParams L m (Exterior.side R)),
    ∀ g : Wave .d3 L, sector .d3 L (count .d3 J b L) g → nsq g = 1 →
    surfaceEnergy .d3 R (R^2*μ) Finset.univ g ≤
      (-pL .d3 J μ L + δ)*vol .d3 R (Finset.univ : Region .d3 L) →
    ∀ O : Region .d3 L,
    let hv := validCellParams_iff_cellParams.mpr hp
    surfaceMean q O (emptyFraction hv hτ q K η g) ≤ 16*b ∧
    Cw * surfaceMean q O (badFraction hv hτ q K η g) ≤ 1/w := by
  obtain ⟨η₀,h₀,H⟩ := hmatch b w η hb hb8 hw he heb
  obtain ⟨e₀,he₀,P⟩ := Defect.reference_fractions hb hb8 hw
  let e := min η₀ e₀
  have hep : 0 < e := lt_min h₀ he₀
  obtain ⟨s₀,hs₀,H⟩ := H e hep (min_le_left _ _)
  obtain ⟨s₁,_,P⟩ := P e hep (min_le_right _ _)
  refine ⟨max s₀ s₁,hs₀.trans (le_max_left _ _),?_⟩
  intro S hS Cw hC ε hε
  have hw' : 0 < w := by linarith
  have hρ := Sec1.rhoStarConst_pos .d3
  let v := min (b*rhoStarConst .d3) ((1/w)/Cw)
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨A,hA,H⟩ := H S ((le_max_left _ _).trans hS) (v/2) (by positivity)
  let M := (1/w)*A/(v/2)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨δ,r₀,hd,hd1,hr₀,P⟩ := P M hM
  obtain ⟨r,τ,hτ,hr,hr',hτε,H⟩ := H r₀ hr₀ ε hε
  refine ⟨τ,hτ,δ,hτε,hd,?_⟩
  filter_upwards [H,P r hr hr',eventually_gt_atTop (0:ℝ)] with R ht hp hR
  intro J μ hJ hRJ hs q hq hgeo
  filter_upwards [ht hJ hRJ hs q ⟨(le_max_left _ _).trans hq.1,hq.2⟩ hgeo,
    hp hJ hRJ hs q ((le_max_right _ _).trans hq.1) hgeo,Defect.large_volume hR hb]
    with L htL hpL hlarge
  intro _ _ heven D K hk hoff m hm g hg hn hE O hpart
  have hV : 0 ≤ vol .d3 R (Finset.univ : Region .d3 L) := (volume_pos .d3 L hR).le
  have hbnd := htL heven D K hk hoff m hm g hg hn
    (hE.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd1) hV))
  have hstd := hpL heven D K hk hoff g hg hn hE
  have hmean : surfaceMean q O (badFraction hpart hτ q K η g) ≤ v := by
    refine surfaceMean_le hv.le (fun z hz => ?_)
    have hz' := (Finset.mem_filter.mp hz).1
    refine (hbnd z hz').trans ?_
    have H' := (hstd z hz').2
    have heq : (v/2)*M = (1/w)*A := by unfold M; field_simp
    have hval := mul_le_mul_of_nonneg_left H' (half_pos hv).le
    rw [← mul_assoc,heq,mul_assoc] at hval
    have hu : A * Defect.badFraction q (Exterior.side R) (readings R) K r e g z ≤ v/2 :=
      le_of_mul_le_mul_left (hval.trans_eq (mul_comm _ _)) (by positivity : (0:ℝ) < 1/w)
    linarith only [hu]
  refine ⟨reference_empty_surface D hpart K hk hoff hR hw hτ he.le hn heb hb hJ hRJ hg hlarge
    (hmean.trans (min_le_left _ _)),?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (hmean.trans (min_le_right _ _))

end WeakExchange.SmoothCollar
