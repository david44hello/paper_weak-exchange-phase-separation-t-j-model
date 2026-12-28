-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRefRead
public import WeakExchange.FlexLeakLaw
public import WeakExchange.GlueAverageDefectSmall
import Mathlib

/-! # Trace loss on the full torus, uniformly over rectangular meshes -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Outside (unifSiteLaw)
open Exterior (readings root)
open GlueAverage.Defect (totalCap factor_pos)

/-- There are no unread sites on the full zone. In particular the trace
loss depends on total kinetic energy and total occupation alone. -/
theorem refLoss_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l N : ℕ} [NeZero L] [NeZero N] [Mesh] {R τ : ℝ},
      2 ≤ N → 1 ≤ l → 20*(2*l+2) ≤ L → 0 < τ → 0 < R → ∀ f : Wave .d3 L,
      refLoss l τ f ≤ C/τ * ((l:ℝ)/R)^2 * (R^2 * kinetic .d3 Finset.univ f) +
        13/(τ*(N:ℝ)) * occupation .d3 Finset.univ f := by
  obtain ⟨C,hC,h⟩ := local_outside_lowExchange_le .d3
  refine ⟨C,hC,?_⟩
  intro L l N _ _ _ R τ hN hl hL ht hr f
  let π := unifSiteLaw .d3 L
  let r : ℝ := loopLen Dim.d3.toNat (2*l)
  unfold refLoss labelMean
  refine le_trans (π.mean_le (g := fun _ => C/τ * ((l:ℝ)/R)^2 *
    (R^2 * kinetic .d3 Finset.univ f) + 13/(τ*(N:ℝ)) * occupation .d3 Finset.univ f) ?_)
    (π.mean_const _).le
  intro v _
  refine (h L l N hN hl hL ht hr (le_refl r) v Finset.univ Finset.univ
    (Finset.subset_univ _) f).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Crude.kinetic_mono (Finset.subset_univ _) f) (sq_nonneg R)) (by positivity)) _

/-- Once the positive threshold is fixed, the loss is small at the scheduled
side length for every mesh and every wave obeying the same total energy bound. -/
theorem refLoss_small {w η τ δ : ℝ} (hw : 0 < w) (hη : 0 < η) (ht : 0 < τ) (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q s : ℕ} [NeZero L] [NeZero (readings R)] [Mesh],
      Exterior.LengthBounds (root R) R s q (Exterior.side R) (readings R) →
      2 ≤ readings R → 1 ≤ Exterior.side R → 20*(2*Exterior.side R+2) ≤ L →
      ∀ g : Wave .d3 L, R^2 * kinetic .d3 Finset.univ g + occupation .d3 Finset.univ g ≤
        totalCap * vol .d3 R (Finset.univ : Region .d3 L) →
      Exterior.factor w η * refLoss (Exterior.side R) τ g ≤
        δ * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨C,hC,h⟩ := refLoss_bound
  let F := Exterior.factor w η
  have hf : 0 < F := factor_pos hw hη
  let A := fun x : ℝ => C/τ * (2*x)^2 + 13/τ * x
  have hu : Tendsto (fun R => F * A (1/root R) * totalCap) atTop (𝓝 0) := by
    have ht' : Tendsto (fun R => 1/root R) atTop (𝓝 0) := by
      simp only [one_div]; exact Exterior.root_grows.inv_tendsto_atTop
    have hc : Continuous A := by unfold A; fun_prop
    simpa [A] using (((hc.tendsto 0).comp ht').const_mul F).mul_const totalCap
  filter_upwards [hu.eventually (gt_mem_nhds hd),eventually_gt_atTop (0:ℝ),
    Exterior.root_grows.eventually_gt_atTop 0] with R hu' hr hroot
  intro L q s _ _ _ hlen hN hl hL g hmass
  let a := 1/root R
  have ha : 0 < a := by unfold a; positivity
  have hside : (Exterior.side R:ℝ)/R ≤ 2*a := by
    simpa only [a,div_eq_mul_inv,one_mul] using hlen.side_ratio
  have hk : C/τ * ((Exterior.side R:ℝ)/R)^2 ≤ A a :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hside 2)
      (by positivity : 0 ≤ C/τ)).trans (le_add_of_nonneg_right (by positivity))
  have ho : 13/(τ*(readings R:ℝ)) ≤ A a := by
    rw [show 13/(τ*(readings R:ℝ)) = 13/τ * (1/(readings R:ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left hlen.read_inv (by positivity : 0 ≤ 13/τ)).trans
      (le_add_of_nonneg_left (by positivity))
  have hk₀ : 0 ≤ kinetic .d3 Finset.univ g :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _
  have ho₀ : 0 ≤ occupation .d3 Finset.univ g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hsum := (h hN hl hL ht hr g).trans (add_le_add
    (mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg R) hk₀))
    (mul_le_mul_of_nonneg_right ho ho₀))
  rw [← mul_add] at hsum
  have hA : 0 ≤ A a := by unfold A; positivity
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hmass hA))
    hf.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu'.le (volume_pos .d3 L hr).le

end WeakExchange.Flex
