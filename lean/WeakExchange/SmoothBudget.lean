-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothCost
import Mathlib

/-! # A direct surface payment for the contour sum -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open Exterior

/-- Total price after summing the surface and its neighboring cubes.
The defect here uses the same phase measurement as the reduction. -/
def Budget (q : ℕ) (_K : Cells d L R w) (b A G : ℝ) (β : Sites d L → ℝ)
    (C₂ μ p ξ : ℝ) (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) (π : Law (Region d L)) : Prop :=
  let O := outerRegion d L q u r
  let s := (q:ℝ)/R
  let γ := stateGamma d R C₂ q β f
  (-p) * vol d R O - ξ * vol d R (Finset.univ : Region d L) -
    collarPayment d s w b A G (collarBoundary d q O) (fun z => min (γ z) (s^d.toNat)) ≤
    π.mean (fun I => localGrand d R μ I f)

/-- The charge is allowed to vary from cube to cube. -/
def BudgetEstimate : Prop :=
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
      ∀ p : ℕ, CellParams L p (Exterior.side R) →
      ∀ h ≤ torusSites .d3 L, ∀ (u : Sites .d3 L → Kind) (g : Wave .d3 L),
      sector .d3 L h g → D.allowed J b M u g → nsq g = 1 →
      ∀ r : ℕ, 10 ≤ r → r+10 ≤ M →
        Budget q K b a c (beta q (Exterior.side R) (readings R) K τ η u g) C₂ (R^2*m)
          (R^2 * R^Dim.d3.toNat * pressure (energy .d3 J) (cutoff .d3 J (8*b)) m)
          ξ u g r (law hq p (Exterior.side R) (outerRegion .d3 L q u r))


def Measured (hp : WeakExchange.Geometry.ValidCellParams L m l) (hτ : 0 < τ)
    (K : Cells d L R w) (b η a C₂ c μ p ξ : ℝ)
    (u : Sites d L → Kind) (f : Wave d L) (r : ℕ) (π : Law (Region d L)) : Prop :=
  ∃ νe νb : ℝ, νe ≤ 16*b ∧ c*νb ≤ 1/w ∧
    GlueComparison q R w μ p ξ a c νe νb (outerRegion d L q u r) π f
      (smoothPartEmpty hp hτ q K η f) (stateGamma d R C₂ q (smoothPartBeta hp hτ q K η f) f)

set_option maxHeartbeats 650000 in
/-- The bad-cell price is the only measurement comparison used on the
first side. In particular the empty volume and all spin labels can be
evaluated in the actual trial ensemble. -/
theorem budget_of_measured (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L q m l M r : ℕ} [NeZero L] (hp : WeakExchange.Geometry.ValidCellParams L m l)
      (D : Grid d L q) {R w J b τ η a C₂ c μ p ξ U : ℝ} (K : Cells d L R w)
      {u : Sites d L → Kind} {f : Wave d L} (hτ : 0 < τ) (π : Law (Region d L))
      (β : Sites d L → ℝ), 4 ≤ L → 0 < J → R = polaronR d (4/J) → 0 < R → 1 ≤ w →
      w ≤ 3*((q:ℝ)/R) → 0 ≤ b → 0 ≤ η → 2*η ≤ b → 0 ≤ a → 0 ≤ c →
      10 ≤ r → r+10 ≤ M → D.allowed J b M u f → nsq f = 1 → (∀ z, 0 ≤ β z) →
      let O := outerRegion d L q u r
      let t := (a+1)*C*3^d.toNat+c
      π.mean (vol d R) = vol d R O →
      Measured (q := q) hp hτ K b η a C₂ c μ p ξ u f r π →
      Transfer d ((q:ℝ)/R) w t U (collarBoundary d q O)
        (smoothPartBeta hp hτ q K η f) (stateGamma d R C₂ q β f) →
      Budget q K b ((a+1)*(1+(B+16))+1) (t+U) β C₂ μ p ξ u f r π := by
  obtain ⟨B,C,hB,hC,hsum⟩ := smooth_total d
  refine ⟨B,C,hB,hC,?_⟩
  intro L q m l M r _ hp D R w J b τ η a C₂ c μ p ξ U K u f hτ π β
    hL hJ hRJ hR hw hw3 hb hη hηb ha hc hr hrM hf hu hβ O t hv hcost htrans
  obtain ⟨νe,νb,he,hb',hglue⟩ := hcost
  have h₀ := hsum (C₂ := C₂) hp D K hτ hJ hRJ hR hw hw3 hb hη hηb ha hc he hb' hr hrM hf hu
  have hs : 0 < (q:ℝ)/R := div_pos (Nat.cast_pos.mpr D.positive) hR
  have h₁ := transfer_payment (A := (a+1)*(1+(B+16))) hs hb
    (by unfold t; positivity : 0 ≤ t) (smoothPartBeta_nonneg hp hτ q K η f) hβ htrans
  unfold GlueComparison at hglue
  dsimp only at hglue
  rw [hv] at hglue
  exact le_trans (sub_le_sub le_rfl (h₀.trans h₁)) (hglue.trans
    (π.mean_le fun I _ => surface_le_local d hL hR μ f I))

end WeakExchange.SmoothCollar
