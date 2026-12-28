-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexBeta
public import WeakExchange.SmoothMatch
import Mathlib

/-! # A surface budget from the common measurement law -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology

open SmoothCollar
def CommonBudget : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
    ∀ b : ℝ, 0 < b → b < 1/8 → ∀ w : ℝ, a ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ c : ℝ, 1000*w ≤ c ∧ ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
    ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧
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
        SmoothCollar.Budget q K b a c (avgBeta (validCellParams_iff_cellParams.mpr hp) K q τ η u g) C₂ (R^2*m)
          (R^2 * R^Dim.d3.toNat * pressure (energy .d3 J) (cutoff .d3 J (8*b)) m)
          ξ u g r (law hq p (Exterior.side R) (outerRegion .d3 L q u r))

set_option maxHeartbeats 950000 in
theorem common_budget (hm : MeasuredEstimate) : CommonBudget := by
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
  refine ⟨ρ,min η₀ (b/2),hρ,hr,by positivity,?_⟩
  intro η hη hη'
  have hηb : 2*η ≤ b := by linarith only [hη'.trans (min_le_right _ _)]
  obtain ⟨c,hc,h⟩ := h η hη (hη'.trans (min_le_left _ _))
  have hw0 := zero_lt_one.trans_le hw1
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  let t := (a+1)*C*3^Dim.d3.toNat+c
  have ht : 0 < t := by unfold t; positivity
  have hct : c ≤ t+t := (le_add_of_nonneg_left (by positivity : 0 ≤ (a+1)*C*3^Dim.d3.toNat)).trans
    (le_add_of_nonneg_right ht.le)
  refine ⟨t+t,hc.trans hct,?_⟩
  intro M hM S hS ε hε
  obtain ⟨τ,hτ,hτ',h⟩ := h M hM S (hct.trans hS) ε hε
  refine ⟨τ,hτ,hτ',?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with R hg hR
  intro J m hJ hRJ hs q hq hper hsize hgeo ξ hξ
  have hs' := hct.trans hsize.1
  have hwq := hc.trans hs'
  filter_upwards [hg hJ hRJ hs q hq hper ⟨hs',hsize.2⟩ hgeo ξ hξ,eventually_ge_atTop 4] with L hgL hL
  intro _ _ he D K hk hk0 p hp h hh u g hsec hf hu r h10 hr'
  let hv := validCellParams_iff_cellParams.mpr hp
  refine hpay hv D K hτ _ _ hL hJ hRJ hR hw1 (by linarith) hb.le hη.le hηb ha0.le
    hc0.le h10 hr' hf hu (avgBeta_nonneg hv K q τ η u g) ?_
    (hgL he D K hk hk0 p hp h hh u g hsec hf hu r h10 hr') ?_
  · exact section8Law_mean_vol hp (by have := hgeo.fine; have := Nat.le_of_dvd (NeZero.pos L) D.divides; omega)
      R (quarticShiftWeights_valid Dim.d3.toNat hq) _
  · exact transfer D ht.le K hv hτ hw0 hR ((le_div_iff₀ hR).mp (by linarith)) h10 hr' hf

end WeakExchange.Flex
