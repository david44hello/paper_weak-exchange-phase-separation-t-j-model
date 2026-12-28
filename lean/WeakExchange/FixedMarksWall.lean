-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedMarksLoops
import Mathlib

/-! # Wall-touching singlet tail bound at every shift via 1D hole-shift averaging -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedMarks

open WeakExchange.Outside WeakExchange.FixedShift WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

/-! ### Wall separation along coordinate lines -/

section WallSeparation

private def stepVec {L : ℕ} (a : Fin Dim.d3.toNat) (m : ℕ) : Sites .d3 L :=
  (m : ZMod L) • (Pi.single a 1 : Sites .d3 L)

private lemma stepVec_zero {L : ℕ} (a : Fin Dim.d3.toNat) :
    stepVec (L := L) a 0 = 0 := by
  simp [stepVec]

private lemma stepVec_one {L : ℕ} (a : Fin Dim.d3.toNat) :
    stepVec (L := L) a 1 = Pi.single a 1 := by
  simp [stepVec]

private lemma stepVec_succ {L : ℕ} (a : Fin Dim.d3.toNat) (m : ℕ) :
    stepVec (L := L) a (m + 1) = stepVec a m + Pi.single a 1 := by
  simp [stepVec, Nat.cast_add, add_smul]

private lemma torusMaxDist_add_stepVec_le {L : ℕ} [NeZero L]
    (a : Fin Dim.d3.toNat) (x : Sites .d3 L) (k : ℕ) :
    torusMaxDist (x + stepVec a k) x ≤ k := by
  rw [Whitney.torusMaxDist_comm]
  refine (Wall.near_iff_torusMaxDist_le (d := .d3) k x (x + stepVec a k)).mp ?_
  refine ⟨Pi.single a (k : ℤ), fun j => ?_, ?_⟩
  · by_cases hj : j = a
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  · funext j
    by_cases hj : j = a
    · subst hj; simp [stepVec]
    · simp [stepVec, Pi.single_eq_of_ne hj]

private lemma sum_wallIndicator_shifts_le_one {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (v z : Sites .d3 L) (a : Fin Dim.d3.toNat) :
    ∑ m ∈ Finset.range l,
      (if Body.cellIdx l v (z - stepVec a m) =
          Body.cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L))
        then (0 : ℝ) else 1) ≤ 1 := by
  let S := (Finset.range l).filter fun m : ℕ =>
    Body.cellIdx l v (z - stepVec a m) ≠
      Body.cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L))
  have hsum :
      (∑ m ∈ Finset.range l,
        if Body.cellIdx l v (z - stepVec a m) =
            Body.cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L))
          then (0 : ℝ) else 1) = (S.card : ℝ) := by
    dsimp only [S]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : Body.cellIdx l v (z - stepVec a m) =
        Body.cellIdx l v (z - stepVec a m + (Pi.single a 1 : Sites .d3 L)) <;> simp [h]
  rw [hsum]
  suffices hcard : S.card ≤ 1 by exact_mod_cast hcard
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
  have hlt₁ : m₁ < l := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
  have hlt₂ : m₂ < l := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
  have hw₁ := (Finset.mem_filter.mp hm₁).2
  have hw₂ := (Finset.mem_filter.mp hm₂).2
  have key : ∀ {p q : ℕ}, p ≤ q → q < l →
      Body.cellIdx l v (z - stepVec a p) ≠
        Body.cellIdx l v (z - stepVec a p + (Pi.single a 1 : Sites .d3 L)) →
      Body.cellIdx l v (z - stepVec a q) ≠
        Body.cellIdx l v (z - stepVec a q + (Pi.single a 1 : Sites .d3 L)) →
      p = q := by
    intro p q hpq hql hp hq
    let i : ℕ := q - p
    have hil : i < l := by dsimp [i]; omega
    have hshift : (z - stepVec a q) + (i : ZMod L) • (Pi.single a 1 : Sites .d3 L) =
        z - stepVec a p := by
      have hqi : p + i = q := by dsimp [i]; omega
      unfold stepVec
      rw [← hqi, Nat.cast_add, add_smul]
      abel
    have hzero := Body.wall_separated l hl h2l v (z - stepVec a q) a i hil hq
      (by rwa [hshift])
    have ha_coord := congrFun hzero a
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at ha_coord
    have hiL : i < L := by omega
    have hval := congrArg ZMod.val ha_coord
    rw [ZMod.val_natCast_of_lt hiL, ZMod.val_zero] at hval
    omega
  rcases le_total m₁ m₂ with hle | hle
  · exact key hle hlt₂ hw₁ hw₂
  · exact (key hle hlt₁ hw₂ hw₁).symm

private lemma sum_wallTouchWt_shifts_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (v z : Sites .d3 L) (a : Fin Dim.d3.toNat) :
    ∑ m ∈ Finset.range l, wallTouchWt l v a (z - stepVec a m) ≤ 2 := by
  unfold wallTouchWt
  rw [Finset.sum_add_distrib]
  have h1 := sum_wallIndicator_shifts_le_one hl h2l v z a
  have h2_eq :
      (∑ m ∈ Finset.range l,
        if Body.cellIdx l v (z - stepVec a m - (Pi.single a 1 : Sites .d3 L)) =
            Body.cellIdx l v
              (z - stepVec a m - (Pi.single a 1 : Sites .d3 L) + (Pi.single a 1 : Sites .d3 L))
          then (0 : ℝ) else 1) =
      ∑ m ∈ Finset.range l,
        if Body.cellIdx l v ((z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m) =
            Body.cellIdx l v
              ((z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m + (Pi.single a 1 : Sites .d3 L))
          then (0 : ℝ) else 1 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : z - stepVec a m - (Pi.single a 1 : Sites .d3 L) =
        (z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m := by abel
    rw [he]
  rw [h2_eq]
  have h2 := sum_wallIndicator_shifts_le_one hl h2l v (z - (Pi.single a 1 : Sites .d3 L)) a
  linarith

private lemma sum_wallTouchWt_succ_shifts_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (v z : Sites .d3 L) (a : Fin Dim.d3.toNat) :
    ∑ m ∈ Finset.range l, wallTouchWt l v a (z - stepVec a (m + 1)) ≤ 2 := by
  have heq : (∑ m ∈ Finset.range l, wallTouchWt l v a (z - stepVec a (m + 1))) =
      ∑ m ∈ Finset.range l, wallTouchWt l v a ((z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : z - stepVec a (m + 1) = (z - (Pi.single a 1 : Sites .d3 L)) - stepVec a m := by
      rw [stepVec_succ]; abel
    rw [he]
  rw [heq]
  exact sum_wallTouchWt_shifts_le hl h2l v (z - (Pi.single a 1 : Sites .d3 L)) a

end WallSeparation

/-! ### Straight-line walks and weighted hole-trace / singlet-shift bounds -/

section LineWalkTransport

private def lineWalk {L : ℕ} (a : Fin Dim.d3.toNat) (x : Sites .d3 L) :
    ℕ → List (Sites .d3 L)
  | 0 => []
  | n + 1 => (x + Pi.single a 1) :: lineWalk a (x + Pi.single a 1) n

private lemma lineWalk_length {L : ℕ} (a : Fin Dim.d3.toNat) (x : Sites .d3 L) (n : ℕ) :
    (lineWalk a x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [lineWalk, ih]

private lemma lineWalk_last {L : ℕ} (a : Fin Dim.d3.toNat) (x : Sites .d3 L) (n : ℕ) :
    Plaquette.walkLast x (lineWalk a x n) = x + stepVec a n := by
  induction n generalizing x with
  | zero => simp [lineWalk, Plaquette.walkLast, stepVec_zero]
  | succ n ih =>
      simp only [lineWalk, Plaquette.walkLast, ih, stepVec_succ]
      abel

private lemma adj_add_single {L : ℕ} [NeZero L] (hL2 : 2 ≤ L)
    (a : Fin Dim.d3.toNat) (x : Sites .d3 L) :
    (torusGraph Dim.d3.toNat L).Adj x (x + Pi.single a 1) := by
  have h0 : (torusGraph Dim.d3.toNat L).Adj (0 : Sites .d3 L) (Pi.single a 1) := by
    have hF0 : (Plaquette.toTorus (0 : Fin Dim.d3.toNat → ℤ) : Sites .d3 L) = 0 := by
      funext j; simp [Plaquette.toTorus]
    have hF1 : (Plaquette.toTorus (Pi.single a (1 : ℤ)) : Sites .d3 L) = Pi.single a 1 := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [Plaquette.toTorus]
      · simp [Plaquette.toTorus, Pi.single_eq_of_ne hj]
    rw [← hF0, ← hF1]
    simpa only [zero_add] using
      Plaquette.adj_of_intStep (L := L) hL2 (Loops.intStep_add (0 : Fin Dim.d3.toNat → ℤ) a (Or.inl rfl))
  simpa only [add_zero] using Plaquette.adj_add_left (x := x) h0

private lemma mem_lineWalk {L : ℕ} (a : Fin Dim.d3.toNat) :
    ∀ {n : ℕ} {x y : Sites .d3 L}, y ∈ x :: lineWalk a x n → ∃ k ≤ n, y = x + stepVec a k
  | 0, x, y, hy => by
      rcases List.mem_singleton.mp hy with rfl
      exact ⟨0, le_rfl, by simp [stepVec_zero]⟩
  | n + 1, x, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨0, Nat.zero_le _, by simp [stepVec_zero]⟩
      · obtain ⟨k, hk, rfl⟩ := mem_lineWalk a hy'
        refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
        rw [stepVec_succ]; abel

private lemma lineWalk_pathCost {L : ℕ} [NeZero L]
    (a : Fin Dim.d3.toNat) (g : TJConf (Sites .d3 L) → ℂ) :
    ∀ (n : ℕ) (x : Sites .d3 L),
      Plaquette.pathCost (stdSign _) g x (lineWalk a x n) =
        ∑ k ∈ Finset.range n,
          ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g
  | 0, _ => by simp [lineWalk, Plaquette.pathCost]
  | n + 1, x => by
      simp only [lineWalk, Plaquette.pathCost, lineWalk_pathCost a g n (x + Pi.single a 1)]
      rw [Finset.sum_range_succ', add_comm]
      have h0 : ordCost (stdSign _) x (x + Pi.single a 1) g =
          ordCost (stdSign _) (x + stepVec a 0) (x + stepVec a (0 + 1)) g := by
        rw [stepVec_zero, stepVec_succ, stepVec_zero, zero_add, add_zero]
      have h1 : (∑ k ∈ Finset.range n,
          ordCost (stdSign _) ((x + Pi.single a 1) + stepVec a k)
            ((x + Pi.single a 1) + stepVec a (k + 1)) g) =
          ∑ k ∈ Finset.range n,
            ordCost (stdSign _) (x + stepVec a (k + 1)) (x + stepVec a (k + 1 + 1)) g := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have e1 : (x + Pi.single a 1) + stepVec a k = x + stepVec a (k + 1) := by
          rw [stepVec_succ]; abel
        have e2 : (x + Pi.single a 1) + stepVec a (k + 1) = x + stepVec a (k + 1 + 1) := by
          rw [stepVec_succ (m := k + 1), stepVec_succ (m := k)]; abel
        rw [e1, e2]
      rw [h0, h1]

/-! #### Exact cutoff-weighted vacancy transport -/

private def weightedStepCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) (ψ : TJConf V → ℂ) (η : TJConf V) : ℝ :=
  if η x = none then
    if η y = none then ϕ x ^ 2 * ‖ψ η‖ ^ 2
    else (1 / 2) * ‖ϕ y • ψ (swapAt x y η) - (ϕ x * holeSign s x y η) • ψ η‖ ^ 2
  else 0

private lemma weightedStepCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) (ψ : TJConf V → ℂ) (η : TJConf V) :
    0 ≤ weightedStepCost s ϕ x y ψ η := by
  unfold weightedStepCost; split_ifs <;> positivity

private def weightedWalkCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) : V → List V → TJConf V → ℝ
  | _, [], _ => 0
  | x, y :: l, η => weightedStepCost s ϕ x y ψ η + weightedWalkCost s ϕ ψ y l (swapAt x y η)

private def weightedPathCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) : V → List V → ℝ
  | _, [] => 0
  | x, y :: l => weightedOrdCost s ϕ x y ψ + weightedPathCost s ϕ ψ y l

private lemma weightedWalkCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) (x : V) (l : List V) (η : TJConf V) :
    0 ≤ weightedWalkCost s ϕ ψ x l η := by
  induction l generalizing x η with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (weightedStepCost_nonneg ..) (ih ..)

private lemma sum_weightedWalkCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) (x : V) (l : List V) :
    ∑ η, weightedWalkCost s ϕ ψ x l η = weightedPathCost s ϕ ψ x l := by
  induction l generalizing x with
  | nil => simp [weightedWalkCost, weightedPathCost]
  | cons y l ih =>
      simp only [weightedWalkCost, weightedPathCost, Finset.sum_add_distrib]
      rw [Plaquette.sum_swapAt x y (weightedWalkCost s ϕ ψ y l), ih]
      rfl

private lemma weightedCovariant_step {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) {x y : V} {η : TJConf V}
    (hx : η x = none) (hy : y ∉ (holes η).erase x) :
    ‖Plaquette.spectSign s ((holes η).erase x) y • (ϕ y • ψ (swapAt x y η)) -
        Plaquette.spectSign s ((holes η).erase x) x • (ϕ x • ψ η)‖ ^ 2 ≤
      2 * weightedStepCost s ϕ x y ψ η := by
  set Z := (holes η).erase x with hZ
  by_cases hyn : η y = none
  · have hyx : y = x := by
      by_contra h
      exact hy (by simp [hZ, h, hyn])
    subst hyx
    rw [Plaquette.swapAt_self, sub_self, norm_zero]
    simpa using weightedStepCost_nonneg s ϕ y y ψ η
  · have h1 : Plaquette.spectSign s Z y • (ϕ y • ψ (swapAt x y η)) -
        Plaquette.spectSign s Z x • (ϕ x • ψ η) =
      Plaquette.spectSign s Z y •
        (ϕ y • ψ (swapAt x y η) - (ϕ x * holeSign s x y η) • ψ η) := by
      rw [Plaquette.holeSign_eq, ← hZ, smul_sub, smul_smul, smul_smul, smul_smul]
      congr 2
      have hsq := Plaquette.spectSign_mul_self s Z y
      linear_combination -(ϕ x * Plaquette.spectSign s Z x) * hsq
    rw [h1, Plaquette.norm_spectSign_smul]
    simp only [weightedStepCost, hx, hyn, ↓reduceIte]
    linarith

private lemma weightedWalk_clear {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) (x : V) (l : List V) (η : TJConf V)
    (hx : η x = none) (hl : ∀ y ∈ l, y ∉ (holes η).erase x) :
    ‖Plaquette.spectSign s ((holes η).erase x) (Plaquette.walkLast x l) •
          (ϕ (Plaquette.walkLast x l) • ψ (η ∘ Plaquette.walkPerm x l)) -
        Plaquette.spectSign s ((holes η).erase x) x • (ϕ x • ψ η)‖ ^ 2 ≤
      2 * l.length * weightedWalkCost s ϕ ψ x l η := by
  induction l generalizing x η with
  | nil => simp [Plaquette.walkLast, Plaquette.walkPerm, weightedWalkCost]
  | cons y l ih =>
      have hy := hl y List.mem_cons_self
      have hZ := Plaquette.erase_holes_swapAt hx hy
      have h2 := ih y (swapAt x y η) (by rw [Plaquette.swapAt_right, hx])
        (fun z hz => by rw [hZ]; exact hl z (List.mem_cons_of_mem _ hz))
      rw [hZ] at h2
      have h1 := weightedCovariant_step s ϕ ψ hx hy
      have h3 := Plaquette.norm_add_sq_le_of (weightedWalkCost_nonneg s ϕ ψ y l _) h1 h2
      have e : η ∘ Plaquette.walkPerm x (y :: l) = swapAt x y η ∘ Plaquette.walkPerm y l := rfl
      rw [e]
      simp only [Plaquette.walkLast, weightedWalkCost, List.length_cons]
      refine le_trans (le_of_eq ?_) h3
      congr 2; abel

private lemma weightedWalk_blocked {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) (x : V) (l : List V) (η : TJConf V)
    (hx : η x = none) (hl : ∃ y ∈ l, y ∈ (holes η).erase x) :
    ‖ϕ x • ψ η‖ ^ 2 ≤ 2 * l.length * weightedWalkCost s ϕ ψ x l η := by
  induction l generalizing x η with
  | nil => simp at hl
  | cons y l ih =>
      by_cases hy : y ∈ (holes η).erase x
      · have hyn : η y = none := Plaquette.mem_holes.mp (Finset.mem_of_mem_erase hy)
        have h1 : weightedStepCost s ϕ x y ψ η = ‖ϕ x • ψ η‖ ^ 2 := by
          simp [weightedStepCost, hx, hyn, Real.norm_eq_abs, mul_pow, sq_abs]
        have h2 := weightedWalkCost_nonneg s ϕ ψ y l (swapAt x y η)
        simp only [weightedWalkCost, List.length_cons, h1]
        push_cast
        have h3 : (0 : ℝ) ≤ l.length := by positivity
        have h4 : (0 : ℝ) ≤ ‖ϕ x • ψ η‖ ^ 2 := by positivity
        nlinarith [mul_nonneg h3 h4, mul_nonneg h3 h2]
      · have hZ := Plaquette.erase_holes_swapAt hx hy
        have h2 := ih y (swapAt x y η) (by rw [Plaquette.swapAt_right, hx]) (by
          obtain ⟨z, hz, hz'⟩ := hl
          rcases List.mem_cons.mp hz with rfl | hz
          · exact absurd hz' hy
          · exact ⟨z, hz, by rw [hZ]; exact hz'⟩)
        have h1 := weightedCovariant_step s ϕ ψ hx hy
        rw [← norm_neg, neg_sub] at h1
        rw [← Plaquette.norm_spectSign_smul s ((holes η).erase x) y] at h2
        have h3 := Plaquette.norm_add_sq_le_of (weightedWalkCost_nonneg s ϕ ψ y l _) h1 h2
        rw [sub_add_cancel, Plaquette.norm_spectSign_smul] at h3
        simpa only [weightedWalkCost, List.length_cons] using h3

private def permConfEquiv {V : Type*} (π : Equiv.Perm V) : TJConf V ≃ TJConf V where
  toFun η := fun z => η (π z)
  invFun η := fun z => η ((π⁻¹ : Equiv.Perm V) z)
  left_inv η := by funext z; simp
  right_inv η := by funext z; simp

private lemma phi_sq_siteOccupation_walk_le {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (ψ : TJConf V → ℂ) (x : V) (w : List V) :
    ϕ x ^ 2 * siteOccupation x ψ ≤
      2 * ϕ (Plaquette.walkLast x w) ^ 2 * siteOccupation (Plaquette.walkLast x w) ψ +
        4 * (w.length : ℝ) * weightedPathCost s ϕ ψ x w := by
  let y := Plaquette.walkLast x w
  let π := Plaquette.walkPerm x w
  have hpt : ∀ η : TJConf V,
      ϕ x ^ 2 * (if η x = none then ‖ψ η‖ ^ 2 else 0) ≤
        2 * ϕ y ^ 2 * (if (η ∘ π) y = none then ‖ψ (η ∘ π)‖ ^ 2 else 0) +
          4 * (w.length : ℝ) * weightedWalkCost s ϕ ψ x w η := by
    intro η
    have hwc_nn := weightedWalkCost_nonneg s ϕ ψ x w η
    have hy_nn : 0 ≤ 2 * ϕ y ^ 2 * (if (η ∘ π) y = none then ‖ψ (η ∘ π)‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    by_cases hx : η x = none
    · rw [ite_eq_left hx]
      have hnorm_x : ϕ x ^ 2 * ‖ψ η‖ ^ 2 = ‖ϕ x • ψ η‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      by_cases hblk : ∃ z ∈ w, z ∈ (holes η).erase x
      · have hb := weightedWalk_blocked s ϕ ψ x w η hx hblk
        rw [hnorm_x]
        have hlen_nn : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg hlen_nn hwc_nn]
      · push Not at hblk
        have hc := weightedWalk_clear s ϕ ψ x w η hx hblk
        have hπy : (η ∘ π) y = none := by
          dsimp only [Function.comp_apply, π, y]
          rw [Loops.walkPerm_walkLast, hx]
        rw [ite_eq_left hπy, hnorm_x]
        set Z := (holes η).erase x
        let A : ℂ := Plaquette.spectSign s Z y • (ϕ y • ψ (η ∘ π))
        let B : ℂ := Plaquette.spectSign s Z x • (ϕ x • ψ η)
        have hA : ‖A‖ ^ 2 = ϕ y ^ 2 * ‖ψ (η ∘ π)‖ ^ 2 := by
          dsimp only [A]
          rw [Plaquette.norm_spectSign_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hB : ‖B‖ = ‖ϕ x • ψ η‖ := Plaquette.norm_spectSign_smul s Z x _
        have htri : ‖B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
          have h1 : ‖B‖ ≤ ‖A‖ + ‖A - B‖ := by
            have := norm_sub_le A (A - B)
            simpa only [sub_sub_cancel] using this
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖A‖ - ‖A - B‖)]
        rw [← hB]
        rw [hA] at htri
        dsimp only [A, B, y, π] at htri ⊢
        linarith
    · rw [ite_eq_right hx, mul_zero]
      have hlen_nn : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
      positivity
  have hsum_y :
      (∑ η : TJConf V, if (η ∘ π) y = none then ‖ψ (η ∘ π)‖ ^ 2 else 0) =
        siteOccupation y ψ :=
    (permConfEquiv π).sum_comp (fun ζ => if ζ y = none then ‖ψ ζ‖ ^ 2 else 0)
  unfold siteOccupation at hsum_y ⊢
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun η _ => hpt η).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_y, sum_weightedWalkCost]

private lemma lineWalk_weightedPathCost {L : ℕ} [NeZero L]
    (a : Fin Dim.d3.toNat) (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ) :
    ∀ (n : ℕ) (x : Sites .d3 L),
      weightedPathCost (stdSign _) ϕ g x (lineWalk a x n) =
        ∑ k ∈ Finset.range n,
          weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g
  | 0, _ => by simp [lineWalk, weightedPathCost]
  | n + 1, x => by
      simp only [lineWalk, weightedPathCost, lineWalk_weightedPathCost a ϕ g n (x + Pi.single a 1)]
      rw [Finset.sum_range_succ', add_comm]
      have h0 : weightedOrdCost (stdSign _) ϕ x (x + Pi.single a 1) g =
          weightedOrdCost (stdSign _) ϕ (x + stepVec a 0) (x + stepVec a (0 + 1)) g := by
        rw [stepVec_zero, stepVec_succ, stepVec_zero, zero_add, add_zero]
      have h1 : (∑ k ∈ Finset.range n,
          weightedOrdCost (stdSign _) ϕ ((x + Pi.single a 1) + stepVec a k)
            ((x + Pi.single a 1) + stepVec a (k + 1)) g) =
          ∑ k ∈ Finset.range n,
            weightedOrdCost (stdSign _) ϕ (x + stepVec a (k + 1)) (x + stepVec a (k + 1 + 1)) g := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have e1 : (x + Pi.single a 1) + stepVec a k = x + stepVec a (k + 1) := by
          rw [stepVec_succ]; abel
        have e2 : (x + Pi.single a 1) + stepVec a (k + 1) = x + stepVec a (k + 1 + 1) := by
          rw [stepVec_succ (m := k + 1), stepVec_succ (m := k)]; abel
        rw [e1, e2]
      rw [h0, h1]

/-! #### Singlet shift along a walk -/

private lemma swapAt_comp_perm {V : Type*} [DecidableEq V]
    (p q : V) (π : Equiv.Perm V) (η : TJConf V) :
    swapAt p q η ∘ π = swapAt (π⁻¹ p) (π⁻¹ q) (η ∘ π) := by
  funext z
  simp only [swapAt, Function.comp_apply]
  congr 1
  by_cases h1 : z = π⁻¹ p
  · subst h1; simp
  · by_cases h2 : z = π⁻¹ q
    · subst h2; simp
    · have hp : π z ≠ p := fun h => h1 (by rw [← h, Loops.perm_inv_apply])
      have hq : π z ≠ q := fun h => h2 (by rw [← h, Loops.perm_inv_apply])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hp hq]

private lemma holes_swapAt_occupied {V : Type*} [Fintype V] [DecidableEq V]
    {p q : V} {η : TJConf V} (hp : η p ≠ none) (hq : η q ≠ none) :
    holes (swapAt p q η) = holes η := by
  ext z
  simp only [Plaquette.mem_holes, swapAt, Function.comp_apply]
  by_cases hzp : z = p
  · subst hzp; simp [hp, hq]
  · by_cases hzq : z = q
    · subst hzq; simp [hp, hq]
    · rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]

private lemma singletIn_shift_walk_le {L : ℕ} [NeZero L]
    (x p q : Sites .d3 L) (w : List (Sites .d3 L)) (g : TJConf (Sites .d3 L) → ℂ) :
    let x' := Plaquette.walkLast x w
    let π := Plaquette.walkPerm x w
    singletIn p q (fun η => η x = none) g ≤
      3 * singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g +
        3 * (w.length : ℝ) * Plaquette.pathCost (stdSign _) g x w := by
  intro x' π
  have hpc_nn : 0 ≤ Plaquette.pathCost (stdSign _) g x w := by
    rw [← Plaquette.sum_walkCost]
    exact Finset.sum_nonneg fun η _ => Plaquette.walkCost_nonneg ..
  have hrhs_nn : 0 ≤ 3 * singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g +
      3 * (w.length : ℝ) * Plaquette.pathCost (stdSign _) g x w := by
    have := Crude.singletIn_nonneg (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g
    positivity
  by_cases hpx : p = x
  · subst hpx
    have h0 : singletIn p q (fun η => η p = none) g = 0 :=
      Finset.sum_eq_zero fun η _ => ite_eq_right (fun h => h.2.1 h.1)
    rw [h0]; exact hrhs_nn
  by_cases hqx : q = x
  · subst hqx
    have h0 : singletIn p q (fun η => η q = none) g = 0 :=
      Finset.sum_eq_zero fun η _ => ite_eq_right (fun h => h.2.2 h.1)
    rw [h0]; exact hrhs_nn
  have hpt : ∀ η : TJConf (Sites .d3 L),
      (if η x = none ∧ η p ≠ none ∧ η q ≠ none then ‖g (swapAt p q η) - g η‖ ^ 2 / 4 else 0) ≤
        3 * (if (η ∘ π) x' = none ∧ (η ∘ π) (π⁻¹ p) ≠ none ∧ (η ∘ π) (π⁻¹ q) ≠ none then
              ‖g (swapAt (π⁻¹ p) (π⁻¹ q) (η ∘ π)) - g (η ∘ π)‖ ^ 2 / 4 else 0) +
        ((3 / 2) * (w.length : ℝ)) *
          (Plaquette.walkCost (stdSign _) g x w (swapAt p q η) +
           Plaquette.walkCost (stdSign _) g x w η) := by
    intro η
    have hw1_nn := Plaquette.walkCost_nonneg (stdSign _) g x w (swapAt p q η)
    have hw2_nn := Plaquette.walkCost_nonneg (stdSign _) g x w η
    have hmid_nn : 0 ≤ 3 * (if (η ∘ π) x' = none ∧ (η ∘ π) (π⁻¹ p) ≠ none ∧ (η ∘ π) (π⁻¹ q) ≠ none then
        ‖g (swapAt (π⁻¹ p) (π⁻¹ q) (η ∘ π)) - g (η ∘ π)‖ ^ 2 / 4 else 0) := by
      split_ifs <;> positivity
    by_cases h : η x = none ∧ η p ≠ none ∧ η q ≠ none
    · rw [ite_eq_left h]
      rcases h with ⟨hx, hp, hq⟩
      have hsw_x : (swapAt p q η) x = none := by
        simp [swapAt, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpx) (Ne.symm hqx), hx]
      have hholes : (holes (swapAt p q η)).erase x = (holes η).erase x := by
        rw [holes_swapAt_occupied hp hq]
      by_cases hblk : ∃ y ∈ w, y ∈ (holes η).erase x
      · have hb_η := Plaquette.walk_blocked (stdSign _) g x w η hx hblk
        have hb_sw := Plaquette.walk_blocked (stdSign _) g x w (swapAt p q η) hsw_x
          (by rwa [hholes])
        have htri : ‖g (swapAt p q η) - g η‖ ^ 2 / 4 ≤
            (1 / 2) * ‖g (swapAt p q η)‖ ^ 2 + (1 / 2) * ‖g η‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g (swapAt p q η)) (g η)) 2
          nlinarith [sq_nonneg (‖g (swapAt p q η)‖ - ‖g η‖)]
        have hlen_nn : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg hlen_nn hw1_nn, mul_nonneg hlen_nn hw2_nn]
      · push Not at hblk
        have hc_η := Plaquette.walk_clear (stdSign _) g x w η hx hblk
        have hc_sw := Plaquette.walk_clear (stdSign _) g x w (swapAt p q η) hsw_x
          (fun y hy => by rw [hholes]; exact hblk y hy)
        rw [hholes] at hc_sw
        have hcond' : (η ∘ π) x' = none ∧ (η ∘ π) (π⁻¹ p) ≠ none ∧ (η ∘ π) (π⁻¹ q) ≠ none := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [Function.comp_apply, π, x']
            rw [Loops.walkPerm_walkLast, hx]
          · simp [Function.comp_apply, hp]
          · simp [Function.comp_apply, hq]
        rw [ite_eq_left hcond']
        set Z := (holes η).erase x
        let s₀ := Plaquette.spectSign (stdSign _) Z x
        let s' := Plaquette.spectSign (stdSign _) Z x'
        let A : ℂ := s₀ • g (swapAt p q η) - s' • g (swapAt p q η ∘ π)
        let B : ℂ := s' • (g (swapAt p q η ∘ π) - g (η ∘ π))
        let C : ℂ := s' • g (η ∘ π) - s₀ • g η
        have hid : s₀ • (g (swapAt p q η) - g η) = A + B + C := by
          dsimp only [A, B, C]; rw [smul_sub, smul_sub]; abel
        have h3sq : ‖A + B + C‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 + 3 * ‖B‖ ^ 2 + 3 * ‖C‖ ^ 2 := by
          have h1 : ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
            (norm_add_le (A + B) C).trans (add_le_add (norm_add_le A B) le_rfl)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖A‖ - ‖B‖), sq_nonneg (‖A‖ - ‖C‖), sq_nonneg (‖B‖ - ‖C‖)]
        have hLHS : ‖s₀ • (g (swapAt p q η) - g η)‖ = ‖g (swapAt p q η) - g η‖ :=
          Plaquette.norm_spectSign_smul (stdSign _) Z x _
        have hA : ‖A‖ ^ 2 ≤ 2 * (w.length : ℝ) * Plaquette.walkCost (stdSign _) g x w (swapAt p q η) := by
          have : ‖A‖ = ‖s' • g (swapAt p q η ∘ π) - s₀ • g (swapAt p q η)‖ := norm_sub_rev _ _
          rw [this]; exact hc_sw
        have hB : ‖B‖ = ‖g (swapAt (π⁻¹ p) (π⁻¹ q) (η ∘ π)) - g (η ∘ π)‖ := by
          dsimp only [B]
          rw [Plaquette.norm_spectSign_smul, swapAt_comp_perm]
        rw [← hLHS, hid, ← hB]
        linarith
    · rw [ite_eq_right h]
      have hlen_nn : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
      positivity
  have hsum_mid :
      (∑ η : TJConf (Sites .d3 L),
        if (η ∘ π) x' = none ∧ (η ∘ π) (π⁻¹ p) ≠ none ∧ (η ∘ π) (π⁻¹ q) ≠ none then
          ‖g (swapAt (π⁻¹ p) (π⁻¹ q) (η ∘ π)) - g (η ∘ π)‖ ^ 2 / 4 else 0) =
      singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g :=
    (permConfEquiv π).sum_comp
      (fun ζ => if ζ x' = none ∧ ζ (π⁻¹ p) ≠ none ∧ ζ (π⁻¹ q) ≠ none then
        ‖g (swapAt (π⁻¹ p) (π⁻¹ q) ζ) - g ζ‖ ^ 2 / 4 else 0)
  unfold singletIn at hsum_mid ⊢
  refine (Finset.sum_le_sum fun η _ => hpt η).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    hsum_mid, Plaquette.sum_swapAt p q (Plaquette.walkCost (stdSign _) g x w),
    Plaquette.sum_walkCost]
  ring

private lemma card_thicken_four_l_le {L l : ℕ} [NeZero L] (hl : 1 ≤ l) (x : Sites .d3 L) :
    ((thicken .d3 (4 * (l : ℝ)) {x}).card : ℝ) ≤ 9 ^ 3 * (l : ℝ) ^ 3 := by
  let box := Fin Dim.d3.toNat → Fin (8 * l + 1)
  let f : box → Sites .d3 L := fun i =>
    x + Plaquette.toTorus (fun j => ((i j).val : ℤ) - ((4 * l : ℕ) : ℤ))
  have hsub : thicken .d3 (4 * (l : ℝ)) {x} ⊆ Finset.univ.image f := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨y, hy, hd⟩
    obtain rfl := (Finset.mem_singleton.mp hy).symm
    have hdist : torusMaxDist x q ≤ 4 * l := by
      rw [Whitney.torusMaxDist_comm]
      have hc : (4 * (l : ℝ)) = ((4 * l : ℕ) : ℝ) := by push_cast; rfl
      rw [hc] at hd
      exact_mod_cast hd
    obtain ⟨u, hu, rfl⟩ := (Wall.near_iff_torusMaxDist_le (d := .d3) (4 * l) x q).mpr hdist
    let i : box := fun j => ⟨(u j + ((4 * l : ℕ) : ℤ)).toNat, by have := abs_le.mp (hu j); omega⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    funext j
    have hj : ((i j).val : ℤ) - ((4 * l : ℕ) : ℤ) = u j := by
      dsimp only [i]; have := abs_le.mp (hu j); omega
    simp only [f, Plaquette.toTorus, Pi.add_apply, hj]
  have hcard_nat : (thicken .d3 (4 * (l : ℝ)) {x}).card ≤ (8 * l + 1) ^ 3 := by
    calc
      (thicken .d3 (4 * (l : ℝ)) {x}).card ≤ (Finset.univ.image f).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset box).card := Finset.card_image_le
      _ = (8 * l + 1) ^ 3 := by
        change Fintype.card (Fin 3 → Fin (8 * l + 1)) = _
        simp
  have hlr : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h9 : ((8 * l + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by push_cast; linarith
  calc
    ((thicken .d3 (4 * (l : ℝ)) {x}).card : ℝ) ≤ (((8 * l + 1 : ℕ) : ℝ) ^ 3) := by
      exact_mod_cast hcard_nat
    _ ≤ (9 * (l : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h9 3
    _ = 9 ^ 3 * (l : ℝ) ^ 3 := by ring

private lemma nearBallSinglets_le_siteOccupation {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (x : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) :
    nearBallSinglets l x g ≤ 9 ^ 6 * (l : ℝ) ^ 6 * siteOccupation x g := by
  let B := thicken .d3 (4 * (l : ℝ)) {x}
  have hc := card_thicken_four_l_le hl x
  have hocc_nn := siteOccupation_nonneg x g
  have hc_nn : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
  unfold nearBallSinglets
  calc
    (∑ p ∈ B, ∑ q ∈ B, singletIn p q (fun η => η x = none) g) ≤
        ∑ _p ∈ B, ∑ _q ∈ B, siteOccupation x g :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
        singletIn_le_siteOccupation p q x g
    _ = ((B.card : ℝ) * (B.card : ℝ)) * siteOccupation x g := by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((9 ^ 3 * (l : ℝ) ^ 3) * (9 ^ 3 * (l : ℝ) ^ 3)) * siteOccupation x g :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc hc hc_nn (by positivity)) hocc_nn
    _ = 9 ^ 6 * (l : ℝ) ^ 6 * siteOccupation x g := by ring

private lemma nearBallSinglets_shift_lineWalk_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (a : Fin Dim.d3.toNat) (x : Sites .d3 L) {n : ℕ} (hn : n ≤ l)
    (g : TJConf (Sites .d3 L) → ℂ) :
    nearBallSinglets l x g ≤
      3 * nearBallSingletsGen (5 * l) (x + stepVec a n) g +
        (3 * 9 ^ 6) * (l : ℝ) ^ 6 * (n : ℝ) *
          Plaquette.pathCost (stdSign _) g x (lineWalk a x n) := by
  let w := lineWalk a x n
  let x' := x + stepVec a n
  have hx' : Plaquette.walkLast x w = x' := lineWalk_last a x n
  have hlen : w.length = n := lineWalk_length a x n
  let π := Plaquette.walkPerm x w
  let B₄ := thicken .d3 (4 * (l : ℝ)) {x}
  let B₅ := thicken .d3 ((5 * l : ℕ) : ℝ) {x'}
  have hmap_mem : ∀ p ∈ B₄, π⁻¹ p ∈ B₅ := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨y, hy, hpx_r⟩
    obtain rfl := (Finset.mem_singleton.mp hy).symm
    have hpx : torusMaxDist p x ≤ 4 * l := by
      have hc : (4 * (l : ℝ)) = ((4 * l : ℕ) : ℝ) := by push_cast; rfl
      rw [hc] at hpx_r
      exact_mod_cast hpx_r
    have hxx' : torusMaxDist x x' ≤ n := by
      rw [Whitney.torusMaxDist_comm]
      exact torusMaxDist_add_stepVec_le a x n
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', Finset.mem_singleton_self x', ?_⟩
    suffices hnat : torusMaxDist (π⁻¹ p) x' ≤ 5 * l by exact_mod_cast hnat
    by_cases hp_mem : p ∈ x :: w
    · have hinv_mem : π⁻¹ p ∈ x :: w := by
        by_contra hnot
        have heq : π (π⁻¹ p) = π⁻¹ p := Plaquette.walkPerm_apply_of_notMem hnot
        rw [Loops.perm_apply_inv] at heq
        exact hnot (heq ▸ hp_mem)
      obtain ⟨k, hk, hkp⟩ := mem_lineWalk a hinv_mem
      have hkx : torusMaxDist (π⁻¹ p) x ≤ k := by
        rw [hkp]
        exact torusMaxDist_add_stepVec_le a x k
      have htr := Whitney.torusMaxDist_triangle (π⁻¹ p) x x'
      omega
    · have hfix : π⁻¹ p = p := Plaquette.walkPerm_symm_apply_of_notMem hp_mem
      rw [hfix]
      have htr := Whitney.torusMaxDist_triangle p x x'
      omega
  have hinj_inv : Set.InjOn (fun p : Sites .d3 L => π⁻¹ p) (B₄ : Set (Sites .d3 L)) :=
    fun _ _ _ _ h => π⁻¹.injective h
  have hsum_mid :
      (∑ p ∈ B₄, ∑ q ∈ B₄, singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g) ≤
        nearBallSingletsGen (5 * l) x' g := by
    unfold nearBallSingletsGen
    calc
      (∑ p ∈ B₄, ∑ q ∈ B₄, singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g) =
          ∑ p' ∈ B₄.image (fun p => π⁻¹ p), ∑ q' ∈ B₄.image (fun q => π⁻¹ q),
            singletIn p' q' (fun η' => η' x' = none) g := by
        rw [Finset.sum_image hinj_inv]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_image hinj_inv]
      _ ≤ ∑ p' ∈ B₄.image (fun p => π⁻¹ p), ∑ q' ∈ B₅,
            singletIn p' q' (fun η' => η' x' = none) g :=
        Finset.sum_le_sum fun p' _ =>
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmap_mem)
            (fun q' _ _ => Crude.singletIn_nonneg p' q' _ g)
      _ ≤ ∑ p' ∈ B₅, ∑ q' ∈ B₅, singletIn p' q' (fun η' => η' x' = none) g :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmap_mem)
          (fun p' _ _ => Finset.sum_nonneg fun q' _ => Crude.singletIn_nonneg p' q' _ g)
  have hpt : ∀ p ∈ B₄, ∀ q ∈ B₄,
      singletIn p q (fun η => η x = none) g ≤
        3 * singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g +
          3 * (n : ℝ) * Plaquette.pathCost (stdSign _) g x w := by
    intro p _ q _
    have h := singletIn_shift_walk_le x p q w g
    dsimp only at h
    rwa [hx', hlen] at h
  have hc := card_thicken_four_l_le hl x
  have hc_nn : 0 ≤ (B₄.card : ℝ) := Nat.cast_nonneg _
  have hpc_nn : 0 ≤ 3 * (n : ℝ) * Plaquette.pathCost (stdSign _) g x w := by
    have : 0 ≤ Plaquette.pathCost (stdSign _) g x w := by
      rw [← Plaquette.sum_walkCost]
      exact Finset.sum_nonneg fun η _ => Plaquette.walkCost_nonneg ..
    positivity
  unfold nearBallSinglets
  calc
    (∑ p ∈ B₄, ∑ q ∈ B₄, singletIn p q (fun η => η x = none) g) ≤
        ∑ p ∈ B₄, ∑ q ∈ B₄,
          (3 * singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g +
            3 * (n : ℝ) * Plaquette.pathCost (stdSign _) g x w) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpt p hp q hq
    _ = 3 * (∑ p ∈ B₄, ∑ q ∈ B₄, singletIn (π⁻¹ p) (π⁻¹ q) (fun η' => η' x' = none) g) +
          ((B₄.card : ℝ) * (B₄.card : ℝ)) *
            (3 * (n : ℝ) * Plaquette.pathCost (stdSign _) g x w) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 3 * nearBallSingletsGen (5 * l) x' g +
          ((9 ^ 3 * (l : ℝ) ^ 3) * (9 ^ 3 * (l : ℝ) ^ 3)) *
            (3 * (n : ℝ) * Plaquette.pathCost (stdSign _) g x w) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum_mid (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul hc hc hc_nn (by positivity)) hpc_nn)
    _ = 3 * nearBallSingletsGen (5 * l) x' g +
          (3 * 9 ^ 6) * (l : ℝ) ^ 6 * (n : ℝ) * Plaquette.pathCost (stdSign _) g x w := by
      ring

end LineWalkTransport

/-! ### Full wall-touching tail estimate at every shift `v` -/

section WallTailEstimate

private lemma lip_stepVec_le {L : ℕ} [NeZero L] (hL2 : 2 ≤ L)
    (ϕ : Sites .d3 L → ℝ) {lip : ℝ} (hlip0 : 0 ≤ lip)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (a : Fin Dim.d3.toNat) :
    ∀ (k : ℕ) (x : Sites .d3 L), |ϕ (x + stepVec a k) - ϕ x| ≤ (k : ℝ) * lip
  | 0, x => by simp [stepVec_zero]
  | k + 1, x => by
      have h1 := lip_stepVec_le hL2 ϕ hlip0 hlip a k x
      have hadj : (torusGraph Dim.d3.toNat L).Adj (x + stepVec a k) (x + stepVec a (k + 1)) := by
        rw [stepVec_succ, ← add_assoc]
        exact adj_add_single hL2 a (x + stepVec a k)
      have h2 := hlip (x + stepVec a k) (x + stepVec a (k + 1)) hadj
      calc
        |ϕ (x + stepVec a (k + 1)) - ϕ x| =
            |(ϕ (x + stepVec a (k + 1)) - ϕ (x + stepVec a k)) +
              (ϕ (x + stepVec a k) - ϕ x)| := by ring_nf
        _ ≤ |ϕ (x + stepVec a (k + 1)) - ϕ (x + stepVec a k)| +
              |ϕ (x + stepVec a k) - ϕ x| := abs_add_le _ _
        _ ≤ lip + (k : ℝ) * lip := add_le_add h2 h1
        _ = ((k + 1 : ℕ) : ℝ) * lip := by push_cast; ring

private lemma sum_wallTouch_step_weightedOrdCost_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L) (hL2 : 2 ≤ L) {R : ℝ} (hR : 0 < R)
    (v : Sites .d3 L) (a : Fin Dim.d3.toNat) {n : ℕ} (hn : n ≤ l)
    (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ x : Sites .d3 L, wallTouchWt l v a x *
      ∑ k ∈ Finset.range n,
        weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) ≤
      (2 / R ^ 2) * weightedKinetic .d3 R ϕ g := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hshift : ∀ k ∈ Finset.range n,
      (∑ x : Sites .d3 L, wallTouchWt l v a x *
        weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) =
      ∑ z : Sites .d3 L, wallTouchWt l v a (z - stepVec a k) *
        weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g := by
    intro k _
    refine (Equiv.sum_comp (Equiv.subRight (stepVec a k))
      (fun x => wallTouchWt l v a x *
        weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g)).symm.trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.subRight_apply]
    have e1 : z - stepVec a k + stepVec a k = z := sub_add_cancel z _
    have e2 : z - stepVec a k + stepVec a (k + 1) = z + Pi.single a 1 := by
      rw [stepVec_succ, ← add_assoc, sub_add_cancel]
    rw [e1, e2]
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
  have hpt : ∀ z : Sites .d3 L,
      (∑ k ∈ Finset.range n, wallTouchWt l v a (z - stepVec a k) *
        weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g) ≤
      2 * weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g := by
    intro z
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (weightedOrdCost_nonneg ..)
    calc
      (∑ k ∈ Finset.range n, wallTouchWt l v a (z - stepVec a k)) ≤
          ∑ k ∈ Finset.range l, wallTouchWt l v a (z - stepVec a k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun k _ _ => wallTouchWt_nonneg l v a _)
      _ ≤ 2 := sum_wallTouchWt_shifts_le hl h2l v z a
  have hedge : (∑ z : Sites .d3 L, weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g) ≤
      (1 / R ^ 2) * weightedKinetic .d3 R ϕ g := by
    let f_e : Sites .d3 L → Sites .d3 L × Sites .d3 L := fun z => (z, z + Pi.single a 1)
    have hsub : Finset.univ.image f_e ⊆ bonds .d3 L Finset.univ := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨z, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, adj_add_single hL2 a z⟩
    have h1 : (∑ z : Sites .d3 L, weightedOrdCost (stdSign _) ϕ z (z + Pi.single a 1) g) ≤
        ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
      rw [← Finset.sum_image (f := fun e : Sites .d3 L × Sites .d3 L =>
        weightedOrdCost (stdSign _) ϕ e.1 e.2 g)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => weightedOrdCost_nonneg ..
    unfold weightedKinetic
    have heq : (1 / R ^ 2) * (R ^ 2 * ∑ e ∈ bonds .d3 L Finset.univ,
        weightedOrdCost (stdSign _) ϕ e.1 e.2 g) =
        ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
      field_simp [hR.ne']
    linarith
  refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
  rw [← Finset.mul_sum]
  have hm := mul_le_mul_of_nonneg_left hedge (by norm_num : (0 : ℝ) ≤ 2)
  have hm_eq : 2 * (1 / R ^ 2 * weightedKinetic .d3 R ϕ g) =
      (2 / R ^ 2) * weightedKinetic .d3 R ϕ g := by ring
  linarith

private lemma sum_wallTouch_step_occ_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (h2l : 2 * l ≤ L)
    (A : Region .d3 L) {r : ℝ} (hr : ((l : ℕ) : ℝ) ≤ r)
    (v : Sites .d3 L) (a : Fin Dim.d3.toNat) {n : ℕ} (hn : n ≤ l)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ x : Sites .d3 L,
      if x ∈ A then
        wallTouchWt l v a x * ∑ k ∈ Finset.range n, siteOccupation (x + stepVec a (k + 1)) g
      else 0) ≤
      2 * occupation .d3 (thicken .d3 r A) g := by
  have hrew : ∀ x : Sites .d3 L,
      (if x ∈ A then
        wallTouchWt l v a x * ∑ k ∈ Finset.range n, siteOccupation (x + stepVec a (k + 1)) g
       else 0) =
      ∑ k ∈ Finset.range n,
        (if x ∈ A then wallTouchWt l v a x else 0) * siteOccupation (x + stepVec a (k + 1)) g := by
    intro x; by_cases hx : x ∈ A <;> simp [hx, Finset.mul_sum]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hshift : ∀ k ∈ Finset.range n,
      (∑ x : Sites .d3 L,
        (if x ∈ A then wallTouchWt l v a x else 0) * siteOccupation (x + stepVec a (k + 1)) g) ≤
      ∑ z : Sites .d3 L,
        (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (k + 1)) else 0) *
          siteOccupation z g := by
    intro k hk
    have hkl : k + 1 ≤ l := by
      have := Finset.mem_range.mp hk; omega
    calc
      (∑ x : Sites .d3 L,
          (if x ∈ A then wallTouchWt l v a x else 0) * siteOccupation (x + stepVec a (k + 1)) g) =
        ∑ z : Sites .d3 L,
          (if z - stepVec a (k + 1) ∈ A then wallTouchWt l v a (z - stepVec a (k + 1)) else 0) *
            siteOccupation z g := by
        refine (Equiv.sum_comp (Equiv.subRight (stepVec a (k + 1)))
          (fun x => (if x ∈ A then wallTouchWt l v a x else 0) *
            siteOccupation (x + stepVec a (k + 1)) g)).symm.trans ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Equiv.subRight_apply, sub_add_cancel]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (siteOccupation_nonneg z g)
        by_cases hxA : z - stepVec a (k + 1) ∈ A
        · have hz_th : z ∈ thicken .d3 r A := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, z - stepVec a (k + 1), hxA, ?_⟩
            have hd : torusMaxDist ((z - stepVec a (k + 1)) + stepVec a (k + 1))
                (z - stepVec a (k + 1)) ≤ k + 1 :=
              torusMaxDist_add_stepVec_le a (z - stepVec a (k + 1)) (k + 1)
            rw [sub_add_cancel] at hd
            have hd_r : (torusMaxDist z (z - stepVec a (k + 1)) : ℝ) ≤ (l : ℝ) := by
              exact_mod_cast (hd.trans hkl)
            exact hd_r.trans hr
          rw [ite_eq_left hxA, ite_eq_left hz_th]
        · rw [ite_eq_right hxA]
          by_cases hz : z ∈ thicken .d3 r A <;> simp [hz, wallTouchWt_nonneg]
  refine (Finset.sum_le_sum hshift).trans ?_
  rw [Finset.sum_comm]
  have hpt : ∀ z : Sites .d3 L,
      (∑ k ∈ Finset.range n,
        (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (k + 1)) else 0) *
          siteOccupation z g) ≤
      2 * (if z ∈ thicken .d3 r A then siteOccupation z g else 0) := by
    intro z
    by_cases hz : z ∈ thicken .d3 r A
    · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (siteOccupation_nonneg z g)
      calc
        (∑ k ∈ Finset.range n, wallTouchWt l v a (z - stepVec a (k + 1))) ≤
            ∑ k ∈ Finset.range l, wallTouchWt l v a (z - stepVec a (k + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            (fun k _ _ => wallTouchWt_nonneg l v a _)
        _ ≤ 2 := sum_wallTouchWt_succ_shifts_le hl h2l v z a
    · simp [hz]
  refine (Finset.sum_le_sum fun z _ => hpt z).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    sum_siteOccupation_eq (thicken .d3 r A) g]

/-- Explicit constant for the wall-touching singlet tail bound. -/
def wallTailConst : ℝ :=
  24 * (8 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16))

lemma wallTailConst_pos : 0 < wallTailConst := by
  have := nearBallGenConst_pos
  unfold wallTailConst; positivity

/-- **Fixed-shift wall-touching singlet tail bound:**
At **every** shift `v`, the `(8 / (κ² l⁵))`-weighted wall-touching ball-singlet sum gains the
full `1 / l` factor without averaging over `v`, giving `O(κ⁻² l²)` times `(1 / R²) weightedKinetic`
plus `lip² occupation`. -/
theorem wallTouch_nearBallSinglets_le {L l : ℕ} [NeZero L]
    (hl : 5 ≤ l) (hL : 360 * l + 10 ≤ L)
    {κ : ℝ} (hκ : 0 < κ)
    (v : Sites .d3 L) (A : Region .d3 L) {r R lip : ℝ}
    (hr : ((5 * l + 3 : ℕ) : ℝ) ≤ r) (hR : 0 < R) (hlip0 : 0 ≤ lip)
    (ϕ : Sites .d3 L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
      ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
        wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) ≤
      (wallTailConst / κ ^ 2) * (l : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
  have hl1 : 1 ≤ l := by omega
  have h2l : 2 * l ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hr_l : (l : ℝ) ≤ r := le_trans (by exact_mod_cast (show l ≤ 5 * l + 3 by omega)) hr
  let E : ℝ := (1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
    lip ^ 2 * occupation .d3 (thicken .d3 r A) g
  have hE : 0 ≤ E := by
    have := weightedKinetic_nonneg (d := .d3) R ϕ g
    have := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
    positivity
  let Hi : Sites .d3 L → Prop := fun x => 2 * (l : ℝ) * lip < |ϕ x|
  let Lo : Sites .d3 L → Prop := fun x => ϕ x ≠ 0 ∧ ¬Hi x
  let _ : DecidablePred Hi := Classical.decPred Hi
  let _ : DecidablePred Lo := Classical.decPred Lo
  -- Bound for a single direction `a`
  have hdir : ∀ a : Fin Dim.d3.toNat,
      (∑ x : Sites .d3 L, wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g)) ≤
        (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
          (l : ℝ) ^ 7 * E := by
    intro a
    have hsplit : ∀ x : Sites .d3 L,
        wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) =
          (if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) +
          (if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) := by
      intro x
      by_cases h0 : ϕ x = 0
      · have hnHi : ¬Hi x := by
          dsimp only [Hi]; rw [h0, abs_zero]
          exact not_lt_of_ge (by positivity)
        have hnLo : ¬Lo x := fun h => h.1 h0
        rw [ite_eq_right hnLo, ite_eq_right hnHi]
        simp [h0]
      · by_cases hH : Hi x
        · have hnLo : ¬Lo x := fun h => h.2 hH
          rw [ite_eq_right hnLo, ite_eq_left hH, zero_add]
        · have hL_x : Lo x := ⟨h0, hH⟩
          rw [ite_eq_left hL_x, ite_eq_right hH, add_zero]
    rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib]
    -- Part A: Low-cutoff sites `Lo x`
    have hLo_bound :
        (∑ x : Sites .d3 L,
          if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
        (9 ^ 6 * 36) * (l : ℝ) ^ 7 * E := by
      have hLo_occ_m : ∀ m ∈ Finset.range l,
          (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
          18 * (l : ℝ) ^ 2 * lip ^ 2 *
            (∑ z : Sites .d3 L,
              (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                siteOccupation z g) +
          (8 * (l : ℝ) / R ^ 2) * weightedKinetic .d3 R ϕ g := by
        intro m hm
        have hml : m + 1 ≤ l := by have := Finset.mem_range.mp hm; omega
        have hml_r : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
        have hpt_x : ∀ x : Sites .d3 L,
            (if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
              18 * (l : ℝ) ^ 2 * lip ^ 2 *
                ((if x ∈ A then wallTouchWt l v a x else 0) *
                  siteOccupation (x + stepVec a (m + 1)) g) +
              4 * (l : ℝ) *
                (wallTouchWt l v a x *
                  ∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) := by
          intro x
          have hw_nn := wallTouchWt_nonneg l v a x
          by_cases hLx : Lo x
          · have hxA : x ∈ A := hsupp x hLx.1
            rw [ite_eq_left hLx, ite_eq_left hxA]
            have htr := phi_sq_siteOccupation_walk_le (stdSign _) ϕ g x (lineWalk a x (m + 1))
            rw [lineWalk_last, lineWalk_length, lineWalk_weightedPathCost] at htr
            have hphi_y : ϕ (x + stepVec a (m + 1)) ^ 2 ≤ 9 * (l : ℝ) ^ 2 * lip ^ 2 := by
              have hx_le : |ϕ x| ≤ 2 * (l : ℝ) * lip := le_of_not_gt hLx.2
              have hstep_lip := (lip_stepVec_le hL2 ϕ hlip0 hlip a (m + 1) x).trans
                (mul_le_mul_of_nonneg_right hml_r hlip0)
              have hy_abs : |ϕ (x + stepVec a (m + 1))| ≤ 3 * (l : ℝ) * lip := by
                have h1 : |ϕ (x + stepVec a (m + 1))| ≤
                    |ϕ (x + stepVec a (m + 1)) - ϕ x| + |ϕ x| := by
                  simpa only [sub_add_cancel] using
                    abs_add_le (ϕ (x + stepVec a (m + 1)) - ϕ x) (ϕ x)
                linarith
              calc
                ϕ (x + stepVec a (m + 1)) ^ 2 = |ϕ (x + stepVec a (m + 1))| ^ 2 := (sq_abs _).symm
                _ ≤ (3 * (l : ℝ) * lip) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
                _ = 9 * (l : ℝ) ^ 2 * lip ^ 2 := by ring
            have hwp_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..
            have hocc_y_nn := siteOccupation_nonneg (x + stepVec a (m + 1)) g
            have h1 : 2 * ϕ (x + stepVec a (m + 1)) ^ 2 * siteOccupation (x + stepVec a (m + 1)) g ≤
                18 * (l : ℝ) ^ 2 * lip ^ 2 * siteOccupation (x + stepVec a (m + 1)) g := by
              have := mul_le_mul_of_nonneg_right hphi_y hocc_y_nn
              linarith
            have h2 : 4 * ((m + 1 : ℕ) : ℝ) *
                (∑ k ∈ Finset.range (m + 1),
                  weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) ≤
                4 * (l : ℝ) *
                  (∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) :=
              mul_le_mul_of_nonneg_right (by linarith) hwp_nn
            have htr' : ϕ x ^ 2 * siteOccupation x g ≤
                18 * (l : ℝ) ^ 2 * lip ^ 2 * siteOccupation (x + stepVec a (m + 1)) g +
                  4 * (l : ℝ) *
                    (∑ k ∈ Finset.range (m + 1),
                      weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left htr' hw_nn
            linarith [show wallTouchWt l v a x *
                (18 * (l : ℝ) ^ 2 * lip ^ 2 * siteOccupation (x + stepVec a (m + 1)) g +
                  4 * (l : ℝ) *
                    ∑ k ∈ Finset.range (m + 1),
                      weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) =
              18 * (l : ℝ) ^ 2 * lip ^ 2 *
                (wallTouchWt l v a x * siteOccupation (x + stepVec a (m + 1)) g) +
              4 * (l : ℝ) *
                (wallTouchWt l v a x *
                  ∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) by ring]
          · rw [ite_eq_right hLx]
            have hocc_nn := siteOccupation_nonneg (x + stepVec a (m + 1)) g
            have hwp_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..
            have ha_nn : 0 ≤ (if x ∈ A then wallTouchWt l v a x else 0) := by
              by_cases hxA : x ∈ A <;> simp [hxA, hw_nn]
            positivity
        refine (Finset.sum_le_sum fun x _ => hpt_x x).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hshift_z :
            (∑ x : Sites .d3 L,
              (if x ∈ A then wallTouchWt l v a x else 0) *
                siteOccupation (x + stepVec a (m + 1)) g) ≤
            ∑ z : Sites .d3 L,
              (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                siteOccupation z g := by
          calc
            _ = ∑ z : Sites .d3 L,
                (if z - stepVec a (m + 1) ∈ A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                  siteOccupation z g := by
              refine (Equiv.sum_comp (Equiv.subRight (stepVec a (m + 1)))
                (fun x => (if x ∈ A then wallTouchWt l v a x else 0) *
                  siteOccupation (x + stepVec a (m + 1)) g)).symm.trans ?_
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Equiv.subRight_apply, sub_add_cancel]
            _ ≤ _ := by
              refine Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right ?_ (siteOccupation_nonneg z g)
              by_cases hxA : z - stepVec a (m + 1) ∈ A
              · have hz_th : z ∈ thicken .d3 r A := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, z - stepVec a (m + 1), hxA, ?_⟩
                  have hd := torusMaxDist_add_stepVec_le a (z - stepVec a (m + 1)) (m + 1)
                  rw [sub_add_cancel] at hd
                  have hd_r : (torusMaxDist z (z - stepVec a (m + 1)) : ℝ) ≤ (l : ℝ) := by
                    exact_mod_cast (hd.trans hml)
                  exact hd_r.trans hr_l
                rw [ite_eq_left hxA, ite_eq_left hz_th]
              · rw [ite_eq_right hxA]
                by_cases hz : z ∈ thicken .d3 r A <;> simp [hz, wallTouchWt_nonneg]
        have hw_kin := sum_wallTouch_step_weightedOrdCost_le hl1 h2l hL2 hR v a hml ϕ g
        have hm1 := mul_le_mul_of_nonneg_left hshift_z (show 0 ≤ 18 * (l : ℝ) ^ 2 * lip ^ 2 by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hw_kin (show 0 ≤ 4 * (l : ℝ) by positivity)
        linarith [show 4 * (l : ℝ) * ((2 / R ^ 2) * weightedKinetic .d3 R ϕ g) =
          (8 * (l : ℝ) / R ^ 2) * weightedKinetic .d3 R ϕ g by ring]
      -- Average `hLo_occ_m` over `m ∈ Finset.range l`
      have hLo_occ_avg :
          (l : ℝ) * (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
          (l : ℝ) * (36 * (l : ℝ) * E) := by
        have hsum_m := Finset.sum_le_sum hLo_occ_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        have hz_sum :
            (∑ z : Sites .d3 L, ∑ m ∈ Finset.range l,
              (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                siteOccupation z g) ≤
            2 * occupation .d3 (thicken .d3 r A) g := by
          have hpt_z : ∀ z : Sites .d3 L,
              (∑ m ∈ Finset.range l,
                (if z ∈ thicken .d3 r A then wallTouchWt l v a (z - stepVec a (m + 1)) else 0) *
                  siteOccupation z g) ≤
              2 * (if z ∈ thicken .d3 r A then siteOccupation z g else 0) := by
            intro z
            by_cases hz : z ∈ thicken .d3 r A
            · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (sum_wallTouchWt_succ_shifts_le hl1 h2l v z a) (siteOccupation_nonneg z g)
            · simp [hz]
          refine (Finset.sum_le_sum fun z _ => hpt_z z).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            sum_siteOccupation_eq (thicken .d3 r A) g]
        have hmul_z := mul_le_mul_of_nonneg_left hz_sum (show 0 ≤ 18 * (l : ℝ) ^ 2 * lip ^ 2 by positivity)
        have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ g
        have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
        have hdiff :
            (l : ℝ) * (36 * (l : ℝ) * E) -
              (18 * (l : ℝ) ^ 2 * lip ^ 2 * (2 * occupation .d3 (thicken .d3 r A) g) +
                (l : ℝ) * ((8 * (l : ℝ) / R ^ 2) * weightedKinetic .d3 R ϕ g)) =
            28 * (l : ℝ) ^ 2 * ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g) := by
          dsimp only [E]; ring
        have hrem : 0 ≤ 28 * (l : ℝ) ^ 2 * ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g) := by positivity
        linarith
      have hLo_occ :
          (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) ≤
          36 * (l : ℝ) * E :=
        le_of_mul_le_mul_left hLo_occ_avg hl_pos
      have hLo_nb :
          (∑ x : Sites .d3 L,
            if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
          9 ^ 6 * (l : ℝ) ^ 6 *
            (∑ x : Sites .d3 L,
              if Lo x then wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hLx : Lo x
        · simp only [hLx, ↓reduceIte]
          have h1 := nearBallSinglets_le_siteOccupation hl1 x g
          have h2 := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (wallTouchWt_nonneg l v a x) (sq_nonneg (ϕ x)))
          linarith [show wallTouchWt l v a x * (ϕ x ^ 2 * (9 ^ 6 * (l : ℝ) ^ 6 * siteOccupation x g)) =
            9 ^ 6 * (l : ℝ) ^ 6 * (wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g)) by ring,
            show (wallTouchWt l v a x * ϕ x ^ 2) * nearBallSinglets l x g =
              wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) by ring,
            show (wallTouchWt l v a x * ϕ x ^ 2) * (9 ^ 6 * (l : ℝ) ^ 6 * siteOccupation x g) =
              9 ^ 6 * (l : ℝ) ^ 6 * (wallTouchWt l v a x * (ϕ x ^ 2 * siteOccupation x g)) by ring]
        · simp [hLx]
      calc
        _ ≤ 9 ^ 6 * (l : ℝ) ^ 6 * (36 * (l : ℝ) * E) :=
          hLo_nb.trans (mul_le_mul_of_nonneg_left hLo_occ (by positivity))
        _ = (9 ^ 6 * 36) * (l : ℝ) ^ 7 * E := by ring
    -- Part B: High-cutoff sites `Hi x`
    have hHi_bound :
        (∑ x : Sites .d3 L,
          if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
        (72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E := by
      have hHi_ratio : ∀ x : Sites .d3 L, Hi x → ∀ k ≤ l,
          ϕ x ^ 2 ≤ 4 * ϕ (x + stepVec a k) ^ 2 := by
        intro x hx k hkl
        have hkl_r : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
        have hstep := (lip_stepVec_le hL2 ϕ hlip0 hlip a k x).trans
          (mul_le_mul_of_nonneg_right hkl_r hlip0)
        have hdiff : |ϕ x| - |ϕ (x + stepVec a k)| ≤ (l : ℝ) * lip := by
          have h1 := abs_sub_abs_le_abs_sub (ϕ x) (ϕ (x + stepVec a k))
          rw [abs_sub_comm] at h1
          exact h1.trans hstep
        have hhalf : (1 / 2) * |ϕ x| < |ϕ (x + stepVec a k)| := by
          dsimp only [Hi] at hx; linarith
        have hle : |ϕ x| ≤ 2 * |ϕ (x + stepVec a k)| := by linarith
        calc
          ϕ x ^ 2 = |ϕ x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |ϕ (x + stepVec a k)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = 4 * |ϕ (x + stepVec a k)| ^ 2 := by ring
          _ = 4 * ϕ (x + stepVec a k) ^ 2 := by rw [sq_abs]
      have hHi_m : ∀ m ∈ Finset.range l,
          (∑ x : Sites .d3 L,
            if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
          12 * (∑ z : Sites .d3 L,
            wallTouchWt l v a (z - stepVec a (m + 1)) *
              (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g)) +
          (24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E := by
        intro m hm
        have hml : m + 1 ≤ l := by have := Finset.mem_range.mp hm; omega
        have hml_r : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
        have hpt_x : ∀ x : Sites .d3 L,
            (if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
              12 * (wallTouchWt l v a x *
                (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g)) +
              (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                ((8 * (wallTouchWt l v a x *
                    ∑ k ∈ Finset.range (m + 1),
                      weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g)) +
                 (4 * lip ^ 2 *
                    (if x ∈ A then wallTouchWt l v a x *
                      ∑ k ∈ Finset.range (m + 1), siteOccupation (x + stepVec a (k + 1)) g
                     else 0))) := by
          intro x
          have hw_nn := wallTouchWt_nonneg l v a x
          have hnb5_nn : 0 ≤ nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g :=
            Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Crude.singletIn_nonneg p q _ g
          by_cases hHx : Hi x
          · have hxA : x ∈ A := by
              apply hsupp; intro h0
              dsimp only [Hi] at hHx; rw [h0, abs_zero] at hHx
              have : 0 ≤ 2 * (l : ℝ) * lip := by positivity
              linarith
            rw [ite_eq_left hHx, ite_eq_left hxA]
            have hsh := nearBallSinglets_shift_lineWalk_le hl1 a x hml g
            rw [lineWalk_pathCost] at hsh
            have hpc_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => Plaquette.ordCost_nonneg ..
            have hsh_l : nearBallSinglets l x g ≤
                3 * nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g +
                  (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                    ∑ k ∈ Finset.range (m + 1),
                      ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g := by
              have hcoef : (3 * 9 ^ 6) * (l : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ≤
                  (3 * 9 ^ 6) * (l : ℝ) ^ 7 := by
                calc
                  (3 * 9 ^ 6) * (l : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ≤
                      (3 * 9 ^ 6) * (l : ℝ) ^ 6 * (l : ℝ) :=
                    mul_le_mul_of_nonneg_left hml_r (by positivity)
                  _ = (3 * 9 ^ 6) * (l : ℝ) ^ 7 := by ring
              have hm_pc := mul_le_mul_of_nonneg_right hcoef hpc_nn
              linarith
            have hphi_m1 := hHi_ratio x hHx (m + 1) hml
            have hterm1 : ϕ x ^ 2 * (3 * nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g) ≤
                12 * (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g) := by
              have := mul_le_mul_of_nonneg_right hphi_m1 hnb5_nn
              linarith
            have hterm2_sum :
                ϕ x ^ 2 * (∑ k ∈ Finset.range (m + 1),
                  ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g) ≤
                8 * (∑ k ∈ Finset.range (m + 1),
                  weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) +
                4 * lip ^ 2 * (∑ k ∈ Finset.range (m + 1),
                  siteOccupation (x + stepVec a (k + 1)) g) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun k hk => ?_
              have hkl : k ≤ l := by have := Finset.mem_range.mp hk; omega
              have hphi_k := hHi_ratio x hHx k hkl
              have hadj_k : (torusGraph Dim.d3.toNat L).Adj (x + stepVec a k) (x + stepVec a (k + 1)) := by
                rw [stepVec_succ, ← add_assoc]
                exact adj_add_single hL2 a (x + stepVec a k)
              have hadj_ord := phi_sq_ordCost_le_of_adj ϕ (hlip _ _ hadj_k) g
              have hmul4 := mul_le_mul_of_nonneg_right hphi_k
                (Plaquette.ordCost_nonneg (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g)
              linarith
            have hmul_phi := mul_le_mul_of_nonneg_left hsh_l (sq_nonneg (ϕ x))
            have hmul_39 := mul_le_mul_of_nonneg_left hterm2_sum
              (show 0 ≤ (3 * 9 ^ 6) * (l : ℝ) ^ 7 by positivity)
            have hcomb_x : ϕ x ^ 2 * nearBallSinglets l x g ≤
                12 * (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g) +
                (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                  (8 * (∑ k ∈ Finset.range (m + 1),
                    weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) +
                   4 * lip ^ 2 * (∑ k ∈ Finset.range (m + 1),
                    siteOccupation (x + stepVec a (k + 1)) g)) := by
              linarith [show ϕ x ^ 2 * ((3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                  ∑ k ∈ Finset.range (m + 1),
                    ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g) =
                (3 * 9 ^ 6) * (l : ℝ) ^ 7 *
                  (ϕ x ^ 2 * ∑ k ∈ Finset.range (m + 1),
                    ordCost (stdSign _) (x + stepVec a k) (x + stepVec a (k + 1)) g) by ring]
            have hmul_w := mul_le_mul_of_nonneg_left hcomb_x hw_nn
            exact hmul_w.trans (le_of_eq (by ring))
          · rw [ite_eq_right hHx]
            have hwp_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g :=
              Finset.sum_nonneg fun _ _ => weightedOrdCost_nonneg ..
            have ho_ite_nn : 0 ≤ (if x ∈ A then wallTouchWt l v a x *
                ∑ k ∈ Finset.range (m + 1), siteOccupation (x + stepVec a (k + 1)) g else 0) := by
              split_ifs
              · exact mul_nonneg hw_nn (Finset.sum_nonneg fun _ _ => siteOccupation_nonneg _ g)
              · exact le_rfl
            positivity
        refine (Finset.sum_le_sum fun x _ => hpt_x x).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hshift_nb :
            (∑ x : Sites .d3 L,
              wallTouchWt l v a x *
                (ϕ (x + stepVec a (m + 1)) ^ 2 *
                  nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g)) =
            ∑ z : Sites .d3 L,
              wallTouchWt l v a (z - stepVec a (m + 1)) *
                (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g) := by
          refine (Equiv.sum_comp (Equiv.subRight (stepVec a (m + 1)))
            (fun x => wallTouchWt l v a x *
              (ϕ (x + stepVec a (m + 1)) ^ 2 *
                nearBallSingletsGen (5 * l) (x + stepVec a (m + 1)) g))).symm.trans ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [Equiv.subRight_apply, sub_add_cancel]
        rw [hshift_nb]
        have hw_kin := sum_wallTouch_step_weightedOrdCost_le hl1 h2l hL2 hR v a hml ϕ g
        have hw_occ := sum_wallTouch_step_occ_le hl1 h2l A hr_l v a hml g
        have h8_kin := mul_le_mul_of_nonneg_left hw_kin (by norm_num : (0 : ℝ) ≤ 8)
        have h4_occ := mul_le_mul_of_nonneg_left hw_occ (show 0 ≤ 4 * lip ^ 2 by positivity)
        have hcomb_eo :
            8 * (∑ x : Sites .d3 L, wallTouchWt l v a x *
              ∑ k ∈ Finset.range (m + 1),
                weightedOrdCost (stdSign _) ϕ (x + stepVec a k) (x + stepVec a (k + 1)) g) +
            4 * lip ^ 2 * (∑ x : Sites .d3 L,
              if x ∈ A then wallTouchWt l v a x *
                ∑ k ∈ Finset.range (m + 1), siteOccupation (x + stepVec a (k + 1)) g else 0) ≤
            16 * E := by
          have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
          have hdiff : 16 * E - (8 * ((2 / R ^ 2) * weightedKinetic .d3 R ϕ g) +
              4 * lip ^ 2 * (2 * occupation .d3 (thicken .d3 r A) g)) =
              8 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by
            dsimp only [E]; ring
          have hrem : 0 ≤ 8 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by positivity
          linarith
        have hmul_39 := mul_le_mul_of_nonneg_left hcomb_eo
          (show 0 ≤ (3 * 9 ^ 6) * (l : ℝ) ^ 7 by positivity)
        have h24 : (3 * 9 ^ 6) * (l : ℝ) ^ 7 * (16 * E) ≤ (24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E := by
          have : 0 ≤ (l : ℝ) ^ 7 * E := by positivity
          nlinarith
        linarith
      -- Average `hHi_m` over `m ∈ Finset.range l`
      have hHi_avg :
          (l : ℝ) * (∑ x : Sites .d3 L,
            if Hi x then wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) else 0) ≤
          (l : ℝ) * ((72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) * (l : ℝ) ^ 7 * E) := by
        have hsum_m := Finset.sum_le_sum hHi_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum_m
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_m
        have hnb5_sum :
            (∑ z : Sites .d3 L, ∑ m ∈ Finset.range l,
              wallTouchWt l v a (z - stepVec a (m + 1)) *
                (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g)) ≤
            2 * (nearBallGenConst * ((5 * l : ℕ) : ℝ) ^ 8 * E) := by
          have hpt_z : ∀ z : Sites .d3 L,
              (∑ m ∈ Finset.range l,
                wallTouchWt l v a (z - stepVec a (m + 1)) *
                  (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g)) ≤
              2 * (ϕ z ^ 2 * nearBallSingletsGen (5 * l) z g) := by
            intro z
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right
              (sum_wallTouchWt_succ_shifts_le hl1 h2l v z a) ?_
            exact mul_nonneg (sq_nonneg (ϕ z))
              (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Crude.singletIn_nonneg p q _ g)
          refine (Finset.sum_le_sum fun z _ => hpt_z z).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_phi_sq_nearBallSingletsGen_le (b := 5 * l) (by omega) (by omega)
              A hr hR hlip0 ϕ hsupp hlip g)
            (by norm_num)
        have h12 := mul_le_mul_of_nonneg_left hnb5_sum (by norm_num : (0 : ℝ) ≤ 12)
        have h24_72 :
            12 * (2 * (nearBallGenConst * ((5 * l : ℕ) : ℝ) ^ 8 * E)) ≤
              (l : ℝ) * ((72 * 5 ^ 8 * nearBallGenConst) * (l : ℝ) ^ 7 * E) := by
          push_cast
          have hdiff : (l : ℝ) * ((72 * 5 ^ 8 * nearBallGenConst) * (l : ℝ) ^ 7 * E) -
              12 * (2 * (nearBallGenConst * (5 * (l : ℝ)) ^ 8 * E)) =
              48 * 5 ^ 8 * nearBallGenConst * (l : ℝ) ^ 8 * E := by ring
          have := nearBallGenConst_pos
          have hrem : 0 ≤ 48 * 5 ^ 8 * nearBallGenConst * (l : ℝ) ^ 8 * E := by positivity
          linarith
        linarith
      exact le_of_mul_le_mul_left hHi_avg hl_pos
    linarith
  have hsum3 :
      (∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
        wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g)) ≤
      3 * ((9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
        (l : ℝ) ^ 7 * E) := by
    refine (Finset.sum_le_sum fun a _ => hdir a).trans (le_of_eq ?_)
    have hc3 : Fintype.card (Fin Dim.d3.toNat) = 3 := rfl
    simp only [Finset.sum_const, Finset.card_univ, hc3, nsmul_eq_mul]
    norm_num
  calc
    (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
        ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
          wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) ≤
      (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
        (3 * ((9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
          (l : ℝ) ^ 7 * E)) :=
      mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ ≤ (wallTailConst / κ ^ 2) * (l : ℝ) ^ 2 * E := by
      unfold wallTailConst
      have := nearBallGenConst_pos
      have hl5 : (l : ℝ) ^ 5 ≠ 0 := (pow_pos hl_pos 5).ne'
      have hκ2 : κ ^ 2 ≠ 0 := (pow_pos hκ 2).ne'
      have heq :
          (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
            (3 * ((9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) *
              (l : ℝ) ^ 7 * E)) =
          (24 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) / κ ^ 2) *
            (l : ℝ) ^ 2 * E := by
        field_simp [hl5, hκ2]
        ring
      rw [heq]
      have hcoef :
          24 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16) ≤
            24 * (8 * (9 ^ 6 * 36 + 72 * 5 ^ 8 * nearBallGenConst + 24 * 9 ^ 6 * 16)) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (by positivity))
          (sq_nonneg _)) hE

end WallTailEstimate

end WeakExchange.FixedMarks
