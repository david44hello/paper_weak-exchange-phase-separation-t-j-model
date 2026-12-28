-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectBudget
import Mathlib

/-! # Quantitative smallness tests for the reference wave -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open Exterior (readings root redVolume)

def totalCap := 4 + kappaConst .d3 + Dim.d3.toReal

lemma totalCap_pos : 0 < totalCap := by
  have := Sec1.kappaConst_pos .d3
  have := Sec1.dim_toReal_pos .d3
  unfold totalCap
  positivity

lemma total_bound (hL : 4 ≤ L) (hR : 0 < R) (hn : nsq f = 1) (hμ : R^2*m ≤ kappaConst .d3+1)
    (ho : occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (he : surfaceEnergy .d3 R (R^2*m) Finset.univ f ≤ vol .d3 R (Finset.univ : Region .d3 L)) :
    R^2 * kinetic .d3 Finset.univ f + occupation .d3 Finset.univ f ≤
      totalCap * vol .d3 R (Finset.univ : Region .d3 L) := by
  have hv := (volume_pos .d3 L hR).le
  have hocc : 0 ≤ occupation .d3 Finset.univ f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hnV := ho.trans (mul_le_of_le_one_left hv (Sec1.rhoStar_lt_one .d3).le)
  have hμn := (mul_le_mul_of_nonneg_right hμ hocc).trans
    (mul_le_mul_of_nonneg_left hnV (by linarith [Sec1.kappaConst_pos .d3]))
  have hx : singlets .d3 Finset.univ f / R^Dim.d3.toNat ≤
      Dim.d3.toReal * vol .d3 R (Finset.univ : Region .d3 L) :=
    (div_le_div_of_nonneg_right (singlets_bound hL hn) (by positivity)).trans_eq
      (mul_div_assoc _ _ _)
  have hbdy : boundary .d3 L Finset.univ = ∅ := by simp [boundary]
  rw [surface_local_eq .d3 hL,hbdy,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,
    zero_div,sub_zero,localGrand,hn,mul_one,mul_div_assoc] at he
  have hbg := mul_nonneg (Sec1.exchangeDensity_pos .d3).le hv
  unfold totalCap vol at *
  linarith only [he,hμn,hx,hbg,hnV,hv]

theorem loss_small (hw : 0 < w) (hη : 0 < η) (ht : 0 < τ) (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q s : ℕ} [NeZero L] [NeZero (readings R)],
      Exterior.LengthBounds (root R) R s q (Exterior.side R) (readings R) →
      2 ≤ readings R → 1 ≤ Exterior.side R → 20*(2*Exterior.side R+2) ≤ L →
      ∀ g : Wave .d3 L, R^2 * kinetic .d3 Finset.univ g + occupation .d3 Finset.univ g ≤
        totalCap * vol .d3 R (Finset.univ : Region .d3 L) →
      Exterior.factor w η * lost (Exterior.side R) (readings R) τ g ≤
        δ * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨C,hC,h⟩ := loss_bound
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
  intro L q s _ _ hlen hN hl hL g hmass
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

lemma choose_delta {C a₀ ε : ℝ} (hC : 0 < C) (hcoef : 0 < a₀) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ (3 + 2*redVolume C + a₀)*δ ≤ a₀*ε := by
  have hB : 0 < 3 + 2*redVolume C + a₀ := by
    have := Sec1.kappaConst_pos .d3
    unfold redVolume; positivity
  refine ⟨min (1/2) (a₀*ε/(3 + 2*redVolume C + a₀)),by positivity,min_le_left _ _,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hB).mp (min_le_right _ _)

lemma settle {A B E U V C a₀ ε : ℝ} (hV : 0 ≤ V) (hcoef : 0 < a₀)
    (hδ : (3 + 2*redVolume C + a₀)*δ ≤ a₀*ε)
    (he : E ≤ δ*V) (hl : A ≤ δ*V) (hu : U ≤ E + (2*redVolume C*δ + δ)*V)
    (hb : a₀ * B ≤ U + δ*V + a₀*A) :
    B ≤ ε*V := by
  apply le_of_mul_le_mul_left _ hcoef
  linarith only [hb,he,hu,mul_le_mul_of_nonneg_left hl hcoef.le,mul_le_mul_of_nonneg_right hδ hV]

end WeakExchange.GlueAverage.Defect
