-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverage
public import WeakExchange.ScaleSelection
import Mathlib

/-! # Full-torus input to the phase reading of the reference wave -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

def whole (L : ℕ) [NeZero L] : Law (Region .d3 L) where
  weight I := if I = ∅ then 1 else 0
  nonnegative _ := by split <;> norm_num
  total := by simp

lemma whole_mean (g : Region .d3 L → ℝ) : (whole L).mean g = g ∅ := by
  simp [Law.mean,whole]

lemma profile (x : Sites .d3 L) : Outside.extProfile (whole L) x = 1 := by
  rw [Outside.extProfile,whole_mean]
  simp

lemma zone (hq : 0 < q) :
    Outside.nonVoidZone .d3 L q (fun _ => .unread) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp
    (show x ∈ (corners .d3 L q).biUnion (cube q) by rw [corners_biUnion_cube hq]; simp)
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by simp⟩,
    Outside.cube_subset_enlarged ha hx⟩

lemma exterior_univ (hL : 4 ≤ L) (R m : ℝ) (g : Wave .d3 L) :
    Outside.exteriorGrand .d3 R m Finset.univ g = surfaceEnergy .d3 R m Finset.univ g := by
  have h : Outside.bondsTouching .d3 L Finset.univ = bonds .d3 L Finset.univ := by
    ext e
    simp [Outside.mem_bondsTouching,bonds]
  rw [surface_local_eq .d3 hL,show boundary .d3 L Finset.univ = ∅ by simp [boundary]]
  simp only [Outside.exteriorGrand,Outside.kineticTouching,h,localGrand,kinetic,
    Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,zero_div,sub_zero]

lemma scale_one (p : Pair .d3 L) (hu : ∀ _ : Sites .d3 L, (1:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    Outside.scalePair p (fun _ => 1) hu = p := by
  have he : (Outside.scalePair p (fun _ => 1) hu).F = p.F := by
    ext ⟨x,i⟩ k
    simp [Outside.scalePair_F_apply]
  have extF (p r : Pair .d3 L) (h₁ : p.Ω = r.Ω) (h₂ : p.χ = r.χ) (h₃ : p.F = r.F) :
      p = r := by
    cases p; cases r
    simp only at h₁ h₂ h₃
    subst_vars
    rfl
  exact extF _ _ rfl rfl he

lemma grid_volume (D : Grid .d3 L q) (R : ℝ) :
    (corners .d3 L q).card * ((q:ℝ)/R)^3 = vol .d3 R (Finset.univ : Region .d3 L) := by
  have hc : (Finset.univ : Region .d3 L).card = (corners .d3 L q).card * q^3 := by
    rw [← corners_biUnion_cube D.positive,Finset.card_biUnion
      (corners_cube_pairwiseDisjoint D.positive D.divides)]
    simp only [card_cube_eq' (d := .d3) (Nat.le_of_dvd (NeZero.pos L) D.divides),
      Finset.sum_const,smul_eq_mul]
    rfl
  rw [vol,hc,Nat.cast_mul,Nat.cast_pow,div_pow,mul_div_assoc]
  rfl

lemma weight_bound (D : Grid .d3 L q) (hJ : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hn : nsq f = 1)
    (ho : occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    {A : Region .d3 L} (ha : A ⊆ corners .d3 L q) :
    ((q:ℝ)/R)^3 * Outside.cubeWeight D J f A ≤
      2 * vol .d3 R (Finset.univ : Region .d3 L) := by
  have hR : 0 < R := hr.symm ▸ polaronR_pos .d3 (by positivity)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr D.positive
  have hρ := Sec1.rhoStarConst_pos .d3
  have he (X : Region .d3 L) :
      ∑ a ∈ corners .d3 L q, D.occ J a X =
        (X.card:ℝ) / (rhoStarConst .d3 * ((q:ℝ)/R)^3) := by
    unfold Grid.occ width blockCount
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [D.partition,Finset.sum_const,nsmul_eq_mul,mul_one,hr,Dim.toNat]
  rw [Exterior.weight_eq]
  refine (mul_le_mul_of_nonneg_left (Absorb.cubeWeight_mono D hJ f ha)
    (by positivity : 0 ≤ ((q:ℝ)/R)^3)).trans ?_
  unfold Absorb.cubeWeight
  rw [Finset.sum_add_distrib,Finset.sum_const,hn,nsmul_eq_mul,mul_one,Finset.sum_comm]
  simp only [← Finset.mul_sum,he]
  rw [mul_add,mul_comm _ ((corners .d3 L q).card:ℝ),grid_volume D]
  have ho' : (∑ x, ((holes x).card:ℝ) * ‖f x‖^2) ≤
      rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) := by
    simpa [occupation] using ho
  rw [show (∑ x, ‖f x‖^2 * ((holes x).card / (rhoStarConst .d3 * ((q:ℝ)/R)^3))) =
      (∑ x, ((holes x).card:ℝ)*‖f x‖^2) / (rhoStarConst .d3 * ((q:ℝ)/R)^3) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring]
  have hs := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ho'
    (show 0 ≤ rhoStarConst .d3 * ((q:ℝ)/R)^3 by positivity)) (by positivity : 0 ≤ ((q:ℝ)/R)^3)
  refine (add_le_add_right hs _).trans_eq ?_
  field_simp
  ring

/-- Full-zone expectations on the actual phase and spin measurement. -/
def mean (l N : ℕ) [NeZero N] (f : Wave .d3 L) (F : Outside.Observable .d3 L N) :=
  Outside.labelMean .d3 L l N (Outside.unifSiteLaw .d3 L) Finset.univ f F

def energyObs (l N : ℕ) [NeZero N] (W : Window) (R μ δ τ : ℝ) (f : Wave .d3 L) :
    Outside.Observable .d3 L N := fun v s ω =>
  let p := Outside.truncPair .d3 L l v (Outside.lowExchangeRegion .d3 L l N τ v Finset.univ s)
    (Outside.readWave .d3 L l N v Finset.univ s f) ω
  (1-δ) * p.excess W R μ Finset.univ + (δ/4) * p.q W R Finset.univ

lemma energy_integrable (l N : ℕ) [NeZero N] (W : Window) (R μ δ τ : ℝ) (f : Wave .d3 L) :
    Outside.SummableLabel l Finset.univ f (energyObs l N W R μ δ τ f) := by
  intro v s
  have ht := Outside.integrable_spinLabelWeight_scalePair_truncPair (l := l) v
    (Outside.lowExchangeRegion .d3 L l N τ v Finset.univ s)
    (Outside.readWave .d3 L l N v Finset.univ s f) (fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) W R μ Finset.univ
  refine ((ht.2.2.2.const_mul (1-δ)).add (ht.2.1.const_mul (δ/4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply,energyObs]
  rw [scale_one _ (fun _ => ⟨zero_le_one,le_rfl⟩)]
  ring

end WeakExchange.GlueAverage.Defect
