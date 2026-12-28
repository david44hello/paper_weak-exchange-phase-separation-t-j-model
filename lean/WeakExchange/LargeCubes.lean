-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Model

/-! # Separation on arbitrarily large cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro Filter Topology

/-- At fixed exchange the scaled side ℓ may exceed any prescribed lower
bound B, including bounds depending on the accuracy. The translation
can depend on the ground state and on the nonempty set of origins. -/
def LargeSpatialAt (d : Dim) (J ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ (ℓ : ℝ) (q L₀ : ℕ),
    B < ℓ ∧ 0 < ℓ ∧ 0 < q ∧ ℓ * polaronR d (4 / J) = q ∧ q ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → L₀ ≤ L →
    ∀ h : ℕ, h ≤ torusSites d L →
      (h : ℝ) ≤ cutoff d J ν * (torusSites d L : ℝ) →
    ∀ ρ : State d L, IsTJGround d L (4 / J) h ρ →
    ∀ O : Finset (Site d.toNat L), O.Nonempty →
      ∃ z : Site d.toNat L, middleFraction d ρ ν ε ℓ q O z ≤ ε

/-- The same threshold controls affinity and the strengthened spatial conclusion. -/
def LargeJointLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ Jν : ℝ, 0 < Jν ∧
    ∀ J : ℝ, 0 < J → J ≤ Jν → HasEnergyLimit d J ∧ AffineAt d J ν ∧ LargeSpatialAt d J ν

end WeakExchange
