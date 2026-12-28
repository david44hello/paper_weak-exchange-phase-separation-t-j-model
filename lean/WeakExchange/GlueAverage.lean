-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAveragePrepare
public import WeakExchange.GlueAverageLocal
import Mathlib

/-! # Section 14. Transfer to the exterior gluing estimate

The reference is a canonical ground state chosen before the surface is
drawn. The local input below concerns a normalized assembled trial and
two charges, for instance after hot-hole removal. The direct version for
the unmodified integrated construction is `marginal_exterior`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open CellSurface Absorb GluePrice JointState
open Exterior (readings)

set_option maxHeartbeats 1000000 in
/-- It suffices to estimate the two prices on a single accurately chosen
reference sector. The tolerance δ may be chosen after q and before L.
In particular there is no thermodynamic limit, minimization, translation
of cut energies or payment for missing volume in the local hypotheses. -/
theorem gluing_of_trials
    (hlocal :
      ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ C₁ : ℝ, 4 ≤ C₁ ∧
      ∀ b : ℝ, 0 < b → b < 1/8 → ∀ w : ℝ, C₁ ≤ w →
      ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ Cw : ℝ, 1000*w ≤ Cw ∧ ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, Cw ≤ S →
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧
      ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
        Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
        1 ≤ R → 0 < R^2*m → R^2*m ≤ kappaConst .d3 + 1 →
        ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc Cw S →
        Exterior.Geometry R w q (Exterior.side R) (readings R) →
        ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L → 2*q < L →
        let V := vol .d3 R (Finset.univ : Region .d3 L)
        let l := Exterior.side R
        let μ := R^2*m
        ∀ (g : Wave .d3 L), sector .d3 L (count .d3 J b L) g → nsq g = 1 →
        surfaceEnergy .d3 R μ Finset.univ g ≤ (-pL .d3 J m L + δ) * V →
        (∀ t : Sites .d3 L, let n := occupation .d3 Finset.univ (shift t g)
          (1-8*b)*rhoStarConst .d3*V - 1 < n ∧ n ≤ (1-8*b)*rhoStarConst .d3*V ∧
          R^2 * kinetic .d3 Finset.univ (shift t g) + n ≤ (4 + kappaConst .d3 + Dim.d3.toReal)*V) →
        ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
        ∀ p : ℕ, CellParams L p l →
        ∀ h ≤ torusSites .d3 L, ∀ (u : Sites .d3 L → Kind) (f : Wave .d3 L),
        sector .d3 L h f → D.allowed J b M u f → nsq f = 1 →
        ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
        let O := outerRegion .d3 L q u r
        let E := Exterior.empty q l (readings R) K τ η u f
        let γ := stateGamma .d3 R C₂ q (Exterior.beta q l (readings R) K τ η u f) f
        O.Nonempty → (Oᶜ).Nonempty →
        ∃ (νe νb a a' : ℝ) (F G : Draw .d3 L q p l → Sites .d3 L → ℝ),
          νe ≤ 16*b ∧ Cw*νb ≤ 1/w ∧ a+a'+1 ≤ C₁ ∧
          avg hq F ≤ firstPrice q R w a C₁ Cw O E γ ∧
          avg hq G ≤ secondPrice q R w a' C₁ Cw νe νb O ∧
          ∀ z, 0 < (draws .d3 L hq p l).weight z → ∀ t,
            ∃ Ξ : Trial .d3 L, nsq Ξ = 1 ∧ surfaceEnergy .d3 R μ Finset.univ Ξ ≤
              jointPrice R μ (left O z) (right (gap R w) O z) f (shift t g) (F z t) (G z t)) :
    Exterior.GluingEstimate := by
  obtain ⟨H,hH,h₂⟩ := hlocal
  refine ⟨H,hH,?_⟩
  intro C₂ hC₂
  obtain ⟨C₁,hC₁,h₁⟩ := h₂ C₂ hC₂
  refine ⟨C₁,by linarith,?_⟩
  intro b hb hb' w hw
  have hw₀ : 4 ≤ w := hC₁.trans hw
  obtain ⟨ρ,η₀,hρ,hρ',hη₀,hη⟩ := h₁ b hb hb' w hw
  refine ⟨ρ,η₀,hρ,hρ',hη₀,?_⟩
  intro η he he'
  obtain ⟨Cw,hCw,hc⟩ := hη η he he'
  refine ⟨Cw,hCw,?_⟩
  intro M hM S hS ε hε
  obtain ⟨τ,hτ,hτ',hlarge⟩ := hc M hM S hS ε hε
  refine ⟨τ,hτ,hτ',?_⟩
  filter_upwards [hlarge,scales .d3 hb hb' hw₀,side_eventually] with R htrial hscale hl
  intro J m hJ hr hs q hq hper hwid hgeo ξ hξ
  obtain ⟨hR,hbig,hsl⟩ := hscale
  obtain ⟨hx,hμ,hμ',hp,hsea⟩ := hsl hJ hr hs
  obtain ⟨δ,hδ,htr⟩ := htrial hJ hr hs hR hμ hμ' q hq hper hwid hgeo
  filter_upwards [htr,hsea,eventually_gt_atTop (2*q),
    prepare hJ hr hb hb' (by linarith : 0 < w) hx hs hμ' hp hξ hδ]
    with L hlc hseaL hL hprep
  intro _ _ hEven D K hk hk' p hp' h hh u f hf hallowed hnorm r hr₀ hr₁
  obtain ⟨hcap,hlim,_,g,hg,hn,hgξ,hgδ,hbudget⟩ := hprep hEven
  refine exterior hq hp' D.divides hL hEven hJ hr hR hw₀ hl (hCw.trans hwid.1)
    hbig (half_pos hξ).le hξ le_rfl hcap hlim hseaL hb K u r hnorm hn hgξ ?_
  intro O E γ ho ho'
  obtain ⟨νe,νb,a,a',F,G,hνe,hνb,ha,hF,hG,hjoin⟩ := hlc hEven hL g hg hn hgδ hbudget
    D K hk hk' p hp' h hh u f hf hallowed hnorm r hr₀ hr₁ ho ho'
  refine ⟨νe,νb,a,a',F,G,hνe,hνb,ha,hF,hG,?_⟩
  intro z hz t
  obtain ⟨Ξ,hunit,hprice⟩ := hjoin z hz t
  exact of_trial hEven hJ hr hunit hprice

set_option maxHeartbeats 1000000 in
/-- A second way to supply the comparison, using just the price bounds
for the actual direction-averaged marginal integrals. The separation,
choice of spin tolerance, dyadic cutoff, common trial and both retained
energies are proved here. The spin parameters precede η. -/
theorem gluing_of_marginals
    (hlocal :
      ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ C₁ : ℝ, 24 ≤ C₁ ∧
      ∀ b : ℝ, 0 < b → b < 1/8 → ∀ w : ℝ, C₁ ≤ w →
      ∃ ς ζ η₀ : ℝ, 0 < ς ∧ ς < 1 ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ Cw : ℝ, 1000*w ≤ Cw ∧ ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, Cw ≤ S →
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧
      ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
        Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
        1 ≤ R → 0 < R^2*m → R^2*m ≤ kappaConst .d3 + 1 →
        ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R (ς*ζ) q → (q:ℝ)/R ∈ Set.Icc Cw S →
        Exterior.Geometry R w q (Exterior.side R) (readings R) →
        ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L → 2*q < L →
        let V := vol .d3 R (Finset.univ : Region .d3 L)
        let l := Exterior.side R
        let μ := R^2*m
        ∀ (g : Wave .d3 L), sector .d3 L (count .d3 J b L) g → ∀ hn : nsq g = 1,
        surfaceEnergy .d3 R μ Finset.univ g ≤ (-pL .d3 J m L + δ) * V →
        (∀ t : Sites .d3 L, let n := occupation .d3 Finset.univ (shift t g)
          (1-8*b)*rhoStarConst .d3*V - 1 < n ∧ n ≤ (1-8*b)*rhoStarConst .d3*V ∧
          R^2 * kinetic .d3 Finset.univ (shift t g) + n ≤ (4 + kappaConst .d3 + Dim.d3.toReal)*V) →
        ∀ (D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
        ∀ (p : ℕ) (hp : CellParams L p l),
        ∀ h ≤ torusSites .d3 L, ∀ (u : Sites .d3 L → Kind) (f : Wave .d3 L),
        sector .d3 L h f → D.allowed J b M u f → ∀ hf : nsq f = 1,
        ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
        let O := outerRegion .d3 L q u r
        let E := Exterior.empty q l (readings R) K τ η u f
        let γ := stateGamma .d3 R C₂ q (Exterior.beta q l (readings R) K τ η u f) f
        ∀ (H : SpinScales .d3 L R w ς ζ η (Crude.dyadicCutoff ς ζ R))
          (hi : ∀ z : Draw .d3 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
          (ha : 8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3),
        ∃ (K' : Cells .d3 L R w) (νe νb a a' : ℝ),
          let c := directionCosts H K K' hp O hi ha τ μ hf hn
          νe ≤ 16*b ∧ Cw*νb ≤ 1/w ∧ a+a'+1 ≤ C₁ ∧
          avg hq (fun z t => (c z t).1) ≤ firstPrice q R w a C₁ Cw O E γ ∧
          avg hq (fun z t => (c z t).2) ≤ secondPrice q R w a' C₁ Cw νe νb O) :
    Exterior.GluingEstimate := by
  apply gluing_of_trials
  obtain ⟨H,hH,h₂⟩ := hlocal
  refine ⟨H,hH,?_⟩
  intro C₂ hC₂
  obtain ⟨C₁,hC₁,h₁⟩ := h₂ C₂ hC₂
  refine ⟨C₁,by linarith,?_⟩
  intro b hb hb' w hw
  have hw₀ : 24 ≤ w := hC₁.trans hw
  obtain ⟨ς,ζ,η₀,hς,hς',hζ,hζ',hη₀,hη⟩ := h₁ b hb hb' w hw
  obtain ⟨θ₀,hθ,hspin⟩ := spin_scales .d3 hw₀ hς hς' hζ hζ'
  have hsζ := (mul_le_of_le_one_left hζ.le hς'.le).trans hζ'
  refine ⟨ς*ζ,min η₀ θ₀,by positivity,hsζ,lt_min hη₀ hθ,?_⟩
  intro η he he'
  obtain ⟨Cw,hCw,hc⟩ := hη η he (le_min_iff.mp he').1
  refine ⟨Cw,hCw,?_⟩
  intro M hM S hS ε hε
  obtain ⟨τ,hτ,hτ',hlarge⟩ := hc M hM S hS ε hε
  refine ⟨τ,hτ,hτ',?_⟩
  filter_upwards [hlarge,hspin,side_eventually] with R hcharge hsc hl
  intro J m hJ hr hs hR hμ hμ' q hq hper hwid hgeo
  obtain ⟨δ,hδ,hd⟩ := hcharge hJ hr hs hR hμ hμ' q hq hper hwid hgeo
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd] with L hcost
  intro _ _ hEven hL V l μ g hg hn heδ hbudget D K hk hk' p hp h hh u f hf hallowed hnorm
    r hr₀ hr₁ O E γ ho ho'
  have hwid' := hCw.trans hwid.1
  have hspinL := hsc.2 hper D.divides η (le_min_iff.mp he').2
  obtain ⟨ht,ht',_,ha,_⟩ := gap_bounds hR (by linarith : 4 ≤ w) hl hwid'
  have hS : outerCorners .d3 L q u r ⊆ corners .d3 L q := Finset.filter_subset _ _
  have hi := both_nonempty hp D.divides ht ht' hS ho ho'
  obtain ⟨K',νe,νb,a,a',hνe,hνb,hc',hF,hG⟩ :=
    hcost hEven hL g hg hn heδ hbudget D K hk hk' p hp h hh u f hf hallowed hnorm
      r hr₀ hr₁ hspinL hi ha
  let c := directionCosts hspinL K K' hp O hi ha τ μ hnorm hn
  refine ⟨νe,νb,a,a',fun z t => (c z t).1,fun z t => (c z t).2,hνe,hνb,hc',hF,hG,?_⟩
  intro z _ t
  have hqL : (q:ℝ) ≤ L := by exact_mod_cast (show q ≤ L by omega)
  have hwL := ((le_div_iff₀ (zero_lt_one.trans_le hR)).mp hwid').trans hqL
  have hRL : R ≤ L := by nlinarith
  have hsz : 2*l+2 ≤ L := by unfold l; omega
  obtain ⟨Ξ,_,hunit,_,_,hprice⟩ := direction_trial hspinL K K' hp O hi ha hnorm hn hsz hτ
    hf hg hμ.le hRL hsc.1 (by linarith) z t
  exact ⟨Ξ,hunit,hprice⟩

end WeakExchange.GlueAverage
