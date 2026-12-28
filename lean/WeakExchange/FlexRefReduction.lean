-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRefRead
public import WeakExchange.FlexTexture
public import WeakExchange.FlexReduction
import Mathlib

/-! # The smooth reduction with empty interior and constant retained weight -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Exterior (redVolume smallCosts smallKinetic)
open GlueAverage.Defect (whole whole_mean profile zone scale_one exterior_univ weight_bound)

set_option maxHeartbeats 850000 in
/-- Specialize Proposition 4.6 to the full torus. The smooth bond cost is
explicit so that it can be discharged at the scheduled reading resolution. -/
theorem full_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {J R m μ δ δ' τ CII ξ : ℝ},
      1/2 ≤ W.α → 2 ≤ N → 1 ≤ l → 2*l ≤ q →
      (loopLen 3 (2*l) : ℝ) ≤ q →
      0 < J → R = polaronR .d3 (4/J) → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < ξ →
      0 ≤ CII → |R^2*m - R^2*μ| ≤ δ' → |R^2*μ| ≤ kappaConst .d3 + 1 →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh] (_D : Grid .d3 L q),
        fixed L q l W R δ' CII →
        ∀ f : Wave .d3 L, nsq f = 1 →
        occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) →
        labelMean .d3 L l τ (Outside.unifSiteLaw .d3 L) Finset.univ f
          (refEnergyObs l W R μ δ τ f) ≤
          surfaceEnergy .d3 R (R^2*m) Finset.univ f +
          (2 * redVolume C * δ + ξ) * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨C,hC,hred⟩ := Flex.proposition_4_6
  refine ⟨C,hC,?_⟩
  intro q l N _ W J R m μ δ δ' τ CII ξ hα hN hl hlq hloop hJ hr hs hd hd' he he' ht hbond hξ
    hII hsl hμ hk hc
  have hrx := hred q l N W (b := 0) (A := 0) (C_φ := 1800) (C_ψ := 4)
    hα hN hl hlq hloop hJ hr hs hd hd' he he' ht hbond hξ (by norm_num) hII
    (by norm_num) (by norm_num) hsl hk hc
  filter_upwards [hrx,eventually_ge_atTop 4] with L h hL
  intro _ _ D hfix f hn ho
  let u : Sites .d3 L → Kind := fun _ => .unread
  have hv : ∀ _ : Sites .d3 L, (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  have hb := h D (u := u) hfix (whole L) (fun _ => 1) (fun _ => 0) hv
    (by simp) (by simp) ∅ (Finset.empty_subset _) (by
      intro I hi
      have hI : I = ∅ := by by_contra hne; simp [whole,hne] at hi
      simp [hI,rim,boundary])
    (by simp [profile]) (by simp) (by simp)
    (by intro z a; simp only [profile]; norm_num; positivity) (by simp)
    (f := f) (fun _ _ _ _ => trivial)
  have h0 : Outside.weightedKinetic .d3 R (fun _ => 0) f = 0 := by
    simp [Outside.weightedKinetic,Outside.weightedOrdCost]
  have h0' : Outside.weightedOccupation (fun _ => 0) f = 0 := by
    simp [Outside.weightedOccupation]
  have hZ : Outside.nonVoidZone .d3 L q u = Finset.univ := zone D.positive
  have hw := weight_bound D hJ hr hn ho (Outside.extNonVoidCubes_subset_corners (q := q) (whole L) u)
  simp only [whole_mean,hZ,Finset.compl_empty,scale_one _ hv,h0,h0',add_zero,mul_zero,sub_zero,
    hn,mul_one,exterior_univ hL] at hb
  have hc0 : Outside.cubeWeight D J f ∅ = 0 := by simp [Outside.cubeWeight]
  rw [hc0,mul_zero,sub_zero] at hb
  have hw0 := Outside.cubeWeight_nonneg D hJ f (Outside.extNonVoidCubes .d3 L q (whole L) u)
  have hc₁ : C * (1 + |R^2 * μ|) * δ ≤ redVolume C * δ := by
    unfold redVolume
    gcongr
  have hR : 0 < R := hr.symm ▸ polaronR_pos .d3 (by positivity)
  have hk0 := mul_le_mul hc₁ hw (by positivity) (by
    have := Sec1.kappaConst_pos .d3
    unfold redVolume; positivity)
  unfold refEnergyObs
  linarith only [hb,hk0]

end WeakExchange.Flex
