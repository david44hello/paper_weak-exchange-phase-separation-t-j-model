-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothResult
import Mathlib

/-! # Two different tolerances for the spin readings -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open Exterior

/-- A gluing statement using only the smooth partition measurements. -/
def MeasuredEstimate : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
    ∀ b : ℝ, 0 < b → b < 1/8 → ∀ w : ℝ, a ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ c : ℝ, 1000*w ≤ c ∧ ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
    ∀ ε : ℝ, 0 < ε → ∃ (τ : ℝ) (hτ : 0 < τ), τ ≤ ε ∧
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc c S →
      Exterior.Geometry R w q (Exterior.side R) (readings R) →
      ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
      ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p : ℕ) (hp : CellParams L p (Exterior.side R)),
      ∀ h ≤ torusSites .d3 L, ∀ (u : Sites .d3 L → Kind) (g : Wave .d3 L),
      sector .d3 L h g → D.allowed J b M u g → nsq g = 1 →
      ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
        Measured (q := q) (validCellParams_iff_cellParams.mpr hp) hτ K b η a C₂ c (R^2*m)
          (R^2 * R^Dim.d3.toNat * pressure (energy .d3 J) (cutoff .d3 J (8*b)) m)
          ξ u g r (law hq p (Exterior.side R) (outerRegion .d3 L q u r))

/-- Only a comparison of truncated bad charges is needed. The phase
tolerance may be much smaller than the smooth tolerance. The parameters
of the two exchange readings need not coincide either. -/
def BadComparison : Prop :=
  ∀ C₂ : ℝ, 1 ≤ C₂ → ∀ b : ℝ, 0 < b → b < 1/8 →
  ∀ w : ℝ, 1 ≤ w → ∀ η : ℝ, 0 < η → 2*η ≤ b →
  ∀ t : ℝ, 0 < t → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ η₀ →
    ∃ U : ℝ, 1000*w ≤ U ∧ ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, U ≤ S →
    ∀ eps₀ : ℝ, 0 < eps₀ → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 < τ), τ ≤ τ₀ →
    ∃ eps' : ℝ, 0 < eps' ∧ eps' ≤ eps₀ ∧
    ∀ᶠ R : ℝ in atTop, ∀ {J : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
    ∀ (q : ℕ), (q:ℝ)/R ∈ Set.Icc U S → Exterior.Geometry R w q (Exterior.side R) (readings R) →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
    ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) (hp : CellParams L p (Exterior.side R)),
    ∀ h ≤ torusSites .d3 L, ∀ (u : Sites .d3 L → Kind) (g : Wave .d3 L),
    sector .d3 L h g → D.allowed J b M u g → nsq g = 1 →
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
      Transfer .d3 ((q:ℝ)/R) w t U (collarBoundary .d3 q (outerRegion .d3 L q u r))
        (smoothPartBeta (validCellParams_iff_cellParams.mpr hp) hτ q K η g)
        (stateGamma .d3 R C₂ q (beta q (Exterior.side R) (readings R) K eps' ε u g) g)

set_option maxHeartbeats 850000 in
theorem budget_of_two (hm : MeasuredEstimate) (hmatch : BadComparison) : BudgetEstimate := by
  obtain ⟨B,C,hB,hC,hpay⟩ := budget_of_measured .d3
  obtain ⟨H,hH,hm⟩ := hm
  refine ⟨H,hH,?_⟩
  intro C₂ h₂
  obtain ⟨a,ha,h⟩ := hm C₂ h₂
  have ha0 := zero_lt_one.trans_le ha
  let A := (a+1)*(1+(B+16))+1
  have haa : a ≤ A := by unfold A; nlinarith
  refine ⟨A,ha.trans haa,?_⟩
  intro b hb hb8 w hw
  have hw1 := ha.trans (haa.trans hw)
  obtain ⟨ρ,η₀,hρ,hr,h₀,h⟩ := h b hb hb8 w (haa.trans hw)
  let η := min η₀ (b/2)
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := by linarith only [show η ≤ b/2 from min_le_right _ _]
  obtain ⟨c,hc,h⟩ := h η hη (min_le_left _ _)
  have hw0 := zero_lt_one.trans_le hw1
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  let t := (a+1)*C*3^Dim.d3.toNat+c
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨ηp,hp,hmatch⟩ := hmatch C₂ (hH.trans h₂) b hb hb8 w hw1 η hη hηb t ht
  refine ⟨ρ,ηp,hρ,hr,hp,?_⟩
  intro ε hε hεp
  obtain ⟨U,hU,Hm⟩ := hmatch ε hε hεp
  have hUT : U ≤ t+U := le_add_of_nonneg_left ht.le
  have hcT : c ≤ t+U := by
    have : 0 < U := lt_of_lt_of_le (by positivity) hU
    unfold t
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right this.le)
  refine ⟨t+U,hU.trans hUT,?_⟩
  intro M hM S hS eps₀ heps
  obtain ⟨τ₀,hτ₀,hm⟩ := Hm M hM S (hUT.trans hS) eps₀ heps
  obtain ⟨τ,hτ,hτ',h⟩ := h M hM S (hcT.trans hS) τ₀ hτ₀
  obtain ⟨r₀,h₁,h₂,hm⟩ := hm τ hτ hτ'
  refine ⟨r₀,h₁,h₂,?_⟩
  filter_upwards [h,hm,eventually_gt_atTop (0:ℝ)] with R hg htr hR
  intro J m hJ hRJ hs q hq hper hsize hgeo ξ hξ
  have hvol (L : ℕ) [NeZero L] (p : ℕ) (hp : CellParams L p (Exterior.side R))
      (hd : q ∣ L) (O : Region .d3 L) :
      (law hq p (Exterior.side R) O).mean (vol .d3 R) = vol .d3 R O :=
    section8Law_mean_vol hp (by have := hgeo.fine; have := Nat.le_of_dvd (NeZero.pos L) hd; omega)
      R (quarticShiftWeights_valid Dim.d3.toNat hq) O
  filter_upwards [hg hJ hRJ hs q hq hper ⟨hcT.trans hsize.1,hsize.2⟩ hgeo ξ hξ,
    htr hJ hRJ q ⟨hUT.trans hsize.1,hsize.2⟩ hgeo,eventually_ge_atTop 4] with L hgL htrL hL
  intro _ _ he D K hk hk0 p hp h hh u g hsec hf hu r hr hr'
  exact hpay (validCellParams_iff_cellParams.mpr hp) D K hτ _ _ hL hJ hRJ hR hw1
    (by have := hU.trans (hUT.trans hsize.1); linarith) hb.le hη.le hηb ha0.le hc0.le hr hr' hf hu
    (fun _ => Outside.betaMean_nonneg ..) (hvol L p hp D.divides _)
    (hgL he D K hk hk0 p hp h hh u g hsec hf hu r hr hr')
    (htrL he D K hk hk0 p hp h hh u g hsec hf hu r hr hr')

end WeakExchange.SmoothCollar

namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

theorem three_dimensional_of_smooth (hg : SmoothCollar.MeasuredEstimate)
    (hb : SmoothCollar.BadComparison) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_budget (SmoothCollar.budget_of_two hg hb)

end WeakExchange
