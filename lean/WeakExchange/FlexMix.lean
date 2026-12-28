-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorCost
import Mathlib

/-! # A single finite law for all shapes and translations -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology

/-- Only the raw and truncated pairs will be needed after integration. -/
structure Ensemble (d : Dim) (L : ℕ) [NeZero L] where
  n : ℕ
  ν : Law (Fin n)
  raw : Fin n → Pair d L
  cut : Fin n → Pair d L

variable {α : Type} [Fintype α] [Nonempty α]
variable {d : Dim} {L q M r : ℕ} [NeZero L]

def flat (α : Type) [Fintype α] [Nonempty α] : Law α where
  weight _ := (Fintype.card α : ℝ)⁻¹
  nonnegative _ := by positivity
  total := by
    have hz : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul,hz]

lemma flat_mean (F : α → ℝ) :
    (flat α).mean F = (∑ a, F a)/(Fintype.card α : ℝ) := by
  simp only [flat,Law.mean,← Finset.mul_sum,div_eq_inv_mul]

lemma mean_sub {β : Type} [Fintype β] (p : Law β) (F G : β → ℝ) :
    p.mean (fun b => F b - G b) = p.mean F - p.mean G := by
  simp only [Law.mean,mul_sub,Finset.sum_sub_distrib]

lemma swap_mean {β : Type} [Fintype β] (p : Law α) (q : Law β) (F : α → β → ℝ) :
    p.mean (fun a => q.mean (F a)) = q.mean (fun b => p.mean (fun a => F a b)) := by
  simp only [Law.mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_left_comm ..

namespace Ensemble
variable (X : α → Ensemble d L)

abbrev Index := Σ a : α, Fin (X a).n
abbrev order := Fintype.equivFin (Index X)

def combined : Law (Fin (Fintype.card (Index X))) where
  weight i := let j := (order X).symm i
              (flat α).weight j.1 * (X j.1).ν.weight j.2
  nonnegative _ := mul_nonneg ((flat α).nonnegative _) (Law.nonnegative ..)
  total := by
    refine (Equiv.sum_comp (order X).symm (fun j : Index X =>
      (flat α).weight j.1 * (X j.1).ν.weight j.2)).trans ?_
    simp only [Index,Fintype.sum_sigma,← Finset.mul_sum]
    refine Eq.trans ?_ (flat α).total
    exact Finset.sum_congr rfl fun a _ => (congrArg ((flat α).weight a * ·) (X a).ν.total).trans
      (mul_one _)

def mix : Ensemble d L where
  n := Fintype.card (Index X)
  ν := combined X
  raw i := let j := (order X).symm i
           (X j.1).raw j.2
  cut i := let j := (order X).symm i
           (X j.1).cut j.2

lemma mean_mix (F : Pair d L → Pair d L → ℝ) :
    (mix X).ν.mean (fun i => F ((mix X).raw i) ((mix X).cut i)) =
      (flat α).mean fun a => (X a).ν.mean fun j => F ((X a).raw j) ((X a).cut j) := by
  refine (Equiv.sum_comp (order X).symm (fun j : Index X =>
    (flat α).weight j.1 * (X j.1).ν.weight j.2 * F ((X j.1).raw j.2) ((X j.1).cut j.2))).trans ?_
  simp only [Index,Fintype.sum_sigma,Law.mean,Finset.mul_sum,mul_assoc]

lemma pos {i : Fin (mix X).n} (h : 0 < (mix X).ν.weight i) :
    let j := (order X).symm i
    0 < (X j.1).ν.weight j.2 :=
  pos_of_mul_pos_right h ((flat α).nonnegative _)

theorem spin_mix (D : Grid d L q) {R w J b η C₂ δ₁ δ₂ : ℝ} (K : Cells d L R w)
    (u : Sites d L → Kind) (g : Wave d L) (β : α → Sites d L → ℝ)
    (h : ∀ a, SpinLabelLaw D (fun _ => K) J b η C₂ 1 δ₁ δ₂ M u g (β a)
      (X a).ν (X a).raw (X a).cut) :
    SpinLabelLaw D (fun _ => K) J b η C₂ 1 δ₁ δ₂ M u g
      (fun z => (flat α).mean (fun a => β a z)) (mix X).ν (mix X).raw (mix X).cut where
  beta_nonneg z := by
    rw [← (flat α).mean_const 0]
    exact (flat α).mean_le fun a _ => (h a).beta_nonneg z
  raw_fits i hi z hz := (h _).raw_fits _ (pos X hi) z hz
  mean_occ_le z hz := by
    rw [mean_mix X (fun p _ => cubeOcc p D R z),← (flat α).mean_const
      (∑ ξ, ‖g ξ‖^2 * D.occ J z (holes ξ))]
    exact (flat α).mean_le fun a _ => (h a).mean_occ_le z hz
  trunc_le_raw i hi z hz := (h _).trunc_le_raw _ (pos X hi) z hz
  outside_le z hz hk := by
    rw [mean_mix X (fun p t => cubeOcc p D R z - cubeOcc t D R z),← (flat α).mean_const δ₁]
    exact (flat α).mean_le fun a _ => (h a).outside_le z hz hk
  beta_le z hz hk := by
    have hh := (flat α).mean_le fun a _ => (h a).beta_le z hz hk
    simp only [Law.mean_add,Law.mean_scale,Law.mean_const] at hh
    rw [mean_mix X (fun _ t => K.badCharge η t (enlarged d L q z))]
    exact hh

end Ensemble

end WeakExchange.Flex
