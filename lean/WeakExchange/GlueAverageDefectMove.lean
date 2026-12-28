-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectNorm
public import WeakExchange.GlueAverageDefectDensity
import Mathlib

/-! # Transport of the two localized charges, including the cell tests -/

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

variable {a z r : Sites .d3 L} {K : Cells .d3 L R w}

lemma corner_sub (hd : q ∣ L) (hz : z ∈ corners .d3 L q) (ha : a ∈ corners .d3 L q) :
    z-a ∈ corners .d3 L q :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => divides_difference hd
    ((Finset.mem_filter.mp hz).2 i) ((Finset.mem_filter.mp ha).2 i)⟩

lemma corner_add (hd : q ∣ L) (hr : r ∈ corners .d3 L q) (z : Sites .d3 L) :
    r+z ∈ corners .d3 L q ↔ z ∈ corners .d3 L q := by
  constructor
  · intro h
    simpa using corner_sub hd h hr
  · intro h
    have h0 : (0 : Sites .d3 L) ∈ corners .d3 L q := by simp [corners]
    simpa [add_comm] using corner_sub hd h (corner_sub hd h0 hr)

lemma move_cube (q : ℕ) (r z : Sites .d3 L) :
    cube q (r+z) = move r (cube q z) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp [cube]

lemma move_enlarged (D : Grid .d3 L q) (hL : 3*q ≤ L)
    (hz : z ∈ corners .d3 L q) (ha : a ∈ corners .d3 L q) :
    enlarged .d3 L q z = move (z-a) (enlarged .d3 L q a) := by
  rw [enlarged_eq_threeCube D.positive D.divides hz, enlarged_eq_threeCube D.positive D.divides ha,
    threeCube_eq_cube D.positive hL,threeCube_eq_cube D.positive hL,← move_cube]
  congr 1
  funext i
  simp [stepBy,← add_assoc]

lemma move_large (K : Cells .d3 L R w) (r z : Sites .d3 L) :
    K.large (r+z) = move r (K.large z) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp [Cells.large]

lemma move_inside (hk : K.offset = 0) (hr : r ∈ corners .d3 L K.k) (Y : Region .d3 L) :
    K.inside (move r Y) = move r (K.inside Y) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move,Cells.inside,Cells.inside,Finset.mem_filter,Finset.mem_filter,
    K.origins_zero hk,corner_add K.divides hr,Cells.box,Cells.box,move_cube]
  simp only [move,Finset.map_subset_map]

lemma charge_move {p p' : Pair .d3 L}
    (h : ∀ x y i j, p.Γ (x,i) (y,j) = p'.Γ (r+x,i) (r+y,j))
    (hχ : ∀ x, p'.χ (r+x) = p.χ x)
    (hk : K.offset = 0) (hr : r ∈ corners .d3 L K.k) (Ω Y : Region .d3 L) (η : ℝ) :
    untruncBadCharge K η Ω p Y = untruncBadCharge K η (move r Ω) p' (move r Y) ∧
    untruncEmptyVolume K η Ω p Y = untruncEmptyVolume K η (move r Ω) p' (move r Y) := by
  have hmap (F : Sites .d3 L → ℝ) : (∑ x ∈ K.inside (move r Y), F x) =
      ∑ x ∈ K.inside Y, F (r+x) := by rw [move_inside hk hr,move,Finset.sum_map]; rfl
  constructor
  · rw [untruncBadCharge,untruncBadCharge,hmap]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [move_large,trace_move h]
    have he : untruncBad R η Ω p (K.large z) ↔
        untruncBad R η (move r Ω) p' (move r (K.large z)) :=
      and_congr (not_congr (full_move h hχ Ω _)) (not_congr (empty_move h Ω _))
    by_cases h₀ : untruncBad R η Ω p (K.large z)
    · rw [ite_eq_left h₀,ite_eq_left (he.mp h₀)]
    · rw [ite_eq_right h₀,ite_eq_right (mt he.mpr h₀)]
  · rw [untruncEmptyVolume,untruncEmptyVolume,hmap]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [move_large,Cells.box,Cells.box,move_cube]
    have he := empty_move (R := R) (η := η) h Ω (K.large z)
    by_cases h₀ : untruncEmpty R η Ω p (K.large z)
    · rw [ite_eq_left h₀,ite_eq_left (he.mp h₀),vol,vol,move,Finset.card_map]
    · rw [ite_eq_right h₀,ite_eq_right (mt he.mpr h₀)]

lemma obs_move (hk : K.offset = 0) (hr : r ∈ corners .d3 L K.k) (Y : Region .d3 L)
    (l : ℕ) (τ η : ℝ) (t v : Sites .d3 L) (s : Sites .d3 L → ZMod N)
    (ω : Sites .d3 L → HubbardDoping.Spin.Label (Sites .d3 L)) (f : Wave .d3 L) :
    betaObs l N K τ η Finset.univ (shift (t+r) f) Y v s ω =
      betaObs l N K τ η Finset.univ (shift t f) (move r Y) (r+v) s (labelsEquiv (tr r) ω) ∧
    vEmptyObs l N K τ η Finset.univ (shift (t+r) f) Y v s ω =
      vEmptyObs l N K τ η Finset.univ (shift t f) (move r Y) (r+v) s (labelsEquiv (tr r) ω) := by
  unfold betaObs vEmptyObs
  rw [move_low]
  exact charge_move (gamma_move t r v s ω f l) (chi_move t r v s ω f l) hk hr _ _ _

end WeakExchange.GlueAverage.Defect
