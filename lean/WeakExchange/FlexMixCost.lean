-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMix
import Mathlib

/-! # Averaging the exterior costs over partition shapes -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology

variable {L q M r : ℕ} [NeZero L]
variable {J R m μ C₂ C₁' C₂' δ ξ : ℝ}
variable {u : Sites .d3 L → Kind} {g : Wave .d3 L}

def Reduction (D : Grid .d3 L q) (W : Window) (J R m μ C₂ C₁' C₂' δ ξ : ℝ) (M r : ℕ)
    (u : Sites .d3 L → Kind) (g : Wave .d3 L) (π : Law (Region .d3 L))
    (X : Ensemble .d3 L) : Prop :=
  let U := hotCore .d3 L q M R C₂ u g r
  let S := collarBoundary .d3 q (outerRegion .d3 L q u r)
  let T := hotZone .d3 L q M R C₂ u g r
  let s := (q:ℝ)/R
  π.mean (fun I => X.ν.mean fun i => cost W q R μ δ (X.cut i) U I) +
    weightedKinetic .d3 R (psiTildeHot q U) g -
    (R^2*m) * weightedOccupation (psiTildeHot q U) g -
    C₁' * δ * s^3 * cubeWeight D J g (active .d3 L q M u) -
    C₂' * s * cubeWeight D J g S -
    C₂' * s * cubeWeight D J g T -
    ξ * vol .d3 R (Finset.univ : Region .d3 L) ≤
  π.mean (fun I => exteriorGrand .d3 R (R^2*m) Iᶜ g)

variable {α : Type} [Fintype α] [Nonempty α]

theorem reduction_mix (D : Grid .d3 L q) (W : Window) (π : Law (Region .d3 L))
    (X : α → Ensemble .d3 L)
    (h : ∀ a, Reduction D W J R m μ C₂ C₁' C₂' δ ξ M r u g π (X a)) :
    Reduction D W J R m μ C₂ C₁' C₂' δ ξ M r u g π (Ensemble.mix X) := by
  have hmean := (flat α).mean_le (fun a _ => h a)
  let U := hotCore .d3 L q M R C₂ u g r
  let F (I : Region .d3 L) (a : α) := (X a).ν.mean fun i => cost W q R μ δ ((X a).cut i) U I
  have he (I) : (Ensemble.mix X).ν.mean
      (fun i => cost W q R μ δ ((Ensemble.mix X).cut i) U I) =
      (flat α).mean (F I) :=
    Ensemble.mean_mix X (fun _ t => cost W q R μ δ t U I)
  unfold Reduction
  dsimp only
  rw [show (hotCore .d3 L q M R C₂ u g r) = U from rfl] at *
  simp_rw [he]
  rw [swap_mean π (flat α) F]
  simp only [mean_sub,Law.mean_add,Law.mean_const] at hmean
  exact hmean

end WeakExchange.Flex
