-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectRead
import Mathlib

/-! # Actual enlarged-cube phase observables, with their volume normalization -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open scoped Classical
open Outside

lemma overlap (D : Grid .d3 L q) (K : Cells .d3 L R w) (z : Sites .d3 L) :
    ((corners .d3 L q).filter fun a => K.box z ⊆ enlarged .d3 L q a).card ≤ 27 := by
  let c := siteCorner q z
  have hc : c ∈ corners .d3 L q := siteCorner_mem_corners D.positive z
  refine (Finset.card_le_card (t := neighborhood .d3 q 1 c) ?_).trans (neighborhood_card c)
  intro a ha
  obtain ⟨ha,hsub⟩ := Finset.mem_filter.mp ha
  have hz : z ∈ K.box z := by simp [Cells.box,cube,K.pos]
  obtain ⟨b,hb,hzb⟩ := Finset.mem_biUnion.mp (hsub hz)
  obtain ⟨hbc,hba⟩ := Finset.mem_filter.mp hb
  have he : c = b := siteCorner_unique_of_mem_cube D.positive D.divides hbc hzb
  rw [he,Absorb.mem_neighborhood_iff D.positive D.divides hbc ha,one_mul,
    Geometry.torusMaxDist_comm]
  exact hba

lemma sum_inside (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (F : Sites .d3 L → ℝ) (hn : ∀ z, 0 ≤ F z) :
    (∑ a ∈ corners .d3 L q, ∑ z ∈ K.inside (enlarged .d3 L q a), F z) ≤
      27 * ∑ z ∈ K.inside Finset.univ, F z := by
  rw [inside_all,Finset.mul_sum]
  simp only [Cells.inside,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap D K z) (hn z)

lemma window_volume (D : Grid .d3 L q) (R : ℝ) (hL : 3*q ≤ L)
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    vol .d3 R (enlarged .d3 L q a) = 27*((q:ℝ)/R)^3 := by
  rw [enlarged_eq_threeCube D.positive D.divides ha,threeCube_eq_cube D.positive hL,
    vol,card_cube_eq' (d := .d3) hL]
  norm_num [Dim.toNat]
  ring

/-- The two inequalities preserve the genuine measurements. The first is
the untruncated bad count with trace, the second the empty-cell volume. -/
theorem sum_windows (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hR : 0 < R) (hN : 2 ≤ N) (hn : nsq f = 1) (l : ℕ) (τ η : ℝ) :
    (∑ z ∈ corners .d3 L q, bad l N K τ η f (enlarged .d3 L q z)) ≤
      27 * bad l N K τ η f Finset.univ ∧
    (∑ z ∈ corners .d3 L q, emptyVol l N K τ η f (enlarged .d3 L q z)) ≤
      27 * emptyVol l N K τ η f Finset.univ := by
  obtain ⟨X,_,_,_,hb,he⟩ := sample hN hn K hR τ η (rawMass l N f)
    (fun v s => integrable_raw_localTrace (l := l) v _ _)
  simp_rw [← hb,← he,Sample.avg]
  constructor
  · rw [← Law.mean_sum,← Law.mean_scale]
    refine X.ν.mean_le fun i _ => sum_inside D K (fun z =>
      if untruncBad R (2*η) (lowExchangeRegion .d3 L l N τ (X.v i) Finset.univ (X.s i))
        (X.raw i) (K.large z) then 1+(X.raw i).localTrace (K.large z) else 0) ?_
    intro z
    split <;> [exact add_nonneg zero_le_one ((X.raw i).localTrace_nonneg _); exact le_rfl]
  · rw [← Law.mean_sum,← Law.mean_scale]
    refine X.ν.mean_le fun i _ => sum_inside D K (fun z =>
      if untruncEmpty R (2*η) (lowExchangeRegion .d3 L l N τ (X.v i) Finset.univ (X.s i))
        (X.raw i) (K.large z) then vol .d3 R (K.box z) else 0) ?_
    intro z
    split
    · unfold vol; positivity
    · exact le_rfl

def translated (f : Wave .d3 L) (F : Wave .d3 L → Region .d3 L → ℝ) (Y : Region .d3 L) :=
  (unifSiteLaw .d3 L).mean (fun t => F (shift t f) Y)

def fraction (R : ℝ) (f : Wave .d3 L) (F : Wave .d3 L → Region .d3 L → ℝ) (Y : Region .d3 L) :=
  translated f F Y / vol .d3 R Y

lemma localize (D : Grid .d3 L q) (hR : 0 < R) (hL : 3*q ≤ L)
    (F : Wave .d3 L → Region .d3 L → ℝ)
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q)
    (hcov : ∀ z ∈ corners .d3 L q,
      translated f F (enlarged .d3 L q z) = translated f F (enlarged .d3 L q a))
    {A B : ℝ}
    (h : ∀ t, A * (∑ z ∈ corners .d3 L q, F (shift t f) (enlarged .d3 L q z)) ≤
      27 * (B * vol .d3 R (Finset.univ : Region .d3 L))) :
    A * fraction R f F (enlarged .d3 L q a) ≤ B := by
  have hs := ((unifSiteLaw .d3 L).mean_le (fun t _ => h t)).trans_eq (Law.mean_const _ _)
  rw [Law.mean_scale,Law.mean_sum _ _ (fun z t => F (shift t f) (enlarged .d3 L q z))] at hs
  change A * (∑ z ∈ corners .d3 L q, translated f F (enlarged .d3 L q z)) ≤ _ at hs
  rw [Finset.sum_congr rfl hcov,Finset.sum_const,nsmul_eq_mul,← grid_volume D] at hs
  have hn : 0 < ((corners .d3 L q).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,ha⟩)
  have hq := D.positive
  rw [fraction,window_volume D R hL ha,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs]

end WeakExchange.GlueAverage.Defect
