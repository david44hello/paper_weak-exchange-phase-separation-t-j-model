-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectReduction
public import WeakExchange.GlueAverageDefectRead
import Mathlib

/-! # From torus excess to the two untruncated reference defects -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open Outside
variable {K : Cells .d3 L R w} {D : Grid .d3 L q} {W : Window} {C₂ c cp c₀ : ℝ}
    {T : Pair .d3 L → Sites .d3 L → ℝ}

lemma cut_budget (hR : 0 < R) (hs : w ≤ 3*((q:ℝ)/R))
    (hc : 0 < c) (hc₀ : 0 < c₀) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hξ : 0 < ξ)
    (ht : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b c cp c₀ ξ T)
    (p : Pair .d3 L) :
    (c*c₀/2) * K.badCharge η p Finset.univ ≤
      (1-δ)*p.excess W R μ Finset.univ + (δ/4)*p.q W R Finset.univ +
        ξ*vol .d3 R (Finset.univ : Region .d3 L) := by
  have h₁ := (mul_le_mul_of_nonneg_left (bad_cover D K hR hs W η C₂ p) hc₀.le).trans
    (show _ ≤ ∑ a ∈ corners .d3 L q, T p a by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => ht.charge_le () p a ha)
  have h₂ := mul_le_mul_of_nonneg_left (ht.sum_le_excess p) (by linarith : 0 ≤ 1-δ)
  have h₃ := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-δ by linarith)
    (mul_nonneg hc.le (Finset.sum_nonneg (s := corners .d3 L q) fun a ha => ht.nonneg p a ha))
  have h₄ := mul_nonneg (show 0 ≤ δ/4 by positivity) (ShiftBounds.q_nonneg p W R Finset.univ)
  have h₅ := mul_nonneg (mul_nonneg hd.le hξ.le) (volume_pos .d3 L hR).le
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,h₂,h₃,h₄,h₅]

lemma factor_pos (hw : 0 < w) (hη : 0 < η) : 0 < Exterior.factor w η :=
  mul_pos (by positivity) (zero_lt_one.trans_le (one_le_cellBadConst .d3 hw.le (by positivity)))

/-- The physical bad charge uses the original kernel. Cutting to the
low-exchange cells incurs only the measured trace loss. -/
theorem bad_le (hR : 1 ≤ R) (hw : 8 ≤ w) (hs : w ≤ 3*((q:ℝ)/R))
    (hc : 0 < c) (hc₀ : 0 < c₀) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hξ : 0 < ξ)
    (ht : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b c cp c₀ ξ T)
    (hN : 2 ≤ N) (hn : nsq f = 1) (hη : 0 < η) (τ : ℝ) (l : ℕ) :
    (c*c₀/2) * bad l N K τ η f Finset.univ ≤ mean l N f (energyObs l N W R μ δ τ f) +
      ξ*vol .d3 R (Finset.univ : Region .d3 L) + (c*c₀/2 * Exterior.factor w η) * lost l N τ f := by
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have hwr : 1 ≤ w*R := one_le_mul_of_one_le_of_one_le (by linarith) hR
  obtain ⟨X,hcost,_,hl,hb,_⟩ := sample hN hn K hr τ η _ (energy_integrable l N W R μ δ τ f)
  rw [← hb,← hl,← hcost]
  let V := vol .d3 R (Finset.univ : Region .d3 L)
  unfold Sample.avg
  rw [← Law.mean_scale,← Law.mean_scale,← X.ν.mean_const (ξ*V),← Law.mean_add,← Law.mean_add]
  apply X.ν.mean_le
  intro i _
  let Ω := lowExchangeRegion .d3 L l N τ (X.v i) Finset.univ (X.s i)
  let φ := readWave .d3 L l N (X.v i) Finset.univ (X.s i) f
  have hraw := untruncBadCharge_pointwise_le (l := l) hr hw' hwr
    (by positivity : 0 < 2*η) K (X.v i) Ω Finset.univ φ (X.ω i)
  dsimp only at hraw
  have hall : thicken .d3 (21*w*R) (Finset.univ : Region .d3 L) = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Crude.self_subset_thicken (by positivity)
      Finset.univ (Finset.mem_univ x)
  rw [hall,show 2*η/2 = η by ring] at hraw
  refine (mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ c*c₀/2)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add_left (cut_budget hr hs hc hc₀ hd hd' hξ ht (X.cut τ i)) _

/-- A bound by ε per volume for the *raw* bad cells gives the stated
empty fraction at the rounded occupation. -/
theorem empty_fraction (hN : 2 ≤ N) (hn : nsq f = 1)
    (hR : 0 < R) (hw : 8 ≤ w) (hη : 0 < η) (hη' : η ≤ b * rhoStarConst .d3)
    (hn' : (1-8*b)*rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) - 1 <
      occupation .d3 Finset.univ f)
    (hV : 1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (hbad : bad l N K τ η f Finset.univ ≤
      b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L)) :
    emptyVol l N K τ η f Finset.univ ≤ 12*b * vol .d3 R (Finset.univ : Region .d3 L) := by
  apply le_of_mul_le_mul_left _ (Sec1.rhoStarConst_pos .d3)
  linarith only [empty_le hN hn K hR hw hη τ l,hn',hV,hbad,
    mul_le_mul_of_nonneg_right hη' (volume_pos .d3 L hR).le]

end WeakExchange.GlueAverage.Defect
