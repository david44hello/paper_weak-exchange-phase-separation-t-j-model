-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the weighted route and offset sums in OutsideCells to separate the plaquette bound
-- from the choice of a cell partition and from the measurement scheme.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLeakLocal
import all WeakExchange.OutsideCells
import Mathlib

/-! # Weighted plaquette transport independent of the exchange instrument -/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardCoexistence.Phys.Plaquette Outside
open scoped Classical

variable {d : Dim} {L b l : ℕ} [NeZero L]

/-- Count adjacent offset pairs before paying for transport. -/
theorem weighted_nearSinglets_of_offsets {H : Type} [NormedAddCommGroup H]
    (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H)
    {K_step : ℝ} (hK_nn : 0 ≤ K_step)
    (hoff_sum : ∀ {v₀ w₀ : Sites d L},
      (torusGraph d.toNat L).Adj v₀ w₀ → Close b v₀ → Close b w₀ →
      ∑ x : Sites d L, ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f ≤ K_step) :
    ∑ x, ϕ x ^ 2 * nearSinglets b x f ≤
      (2 * (b:ℝ) + 1)^d.toNat * (2 * (d.toNat:ℝ) * K_step) := by
  unfold nearSinglets
  have hrew : ∑ x : Sites d L, ϕ x ^ 2 * ∑ u : Sites d L, ∑ w : Sites d L,
      (if (torusGraph d.toNat L).Adj u w ∧
          HubbardCoexistence.Phys.Near b x u ∧
          HubbardCoexistence.Phys.Near b x w then
        singletIn u w (fun η => η x = none) f else 0) =
      ∑ v₀ : Sites d L, ∑ w₀ : Sites d L,
        if (torusGraph d.toNat L).Adj v₀ w₀ ∧ Close b v₀ ∧ Close b w₀ then
          ∑ x : Sites d L, ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f
        else 0 := by
    have e : ∀ x : Sites d L,
        ϕ x ^ 2 * ∑ u : Sites d L, ∑ w : Sites d L,
          (if (torusGraph d.toNat L).Adj u w ∧
              HubbardCoexistence.Phys.Near b x u ∧
              HubbardCoexistence.Phys.Near b x w then
            singletIn u w (fun η => η x = none) f else 0) =
        ∑ v₀ : Sites d L, ∑ w₀ : Sites d L,
          if (torusGraph d.toNat L).Adj v₀ w₀ ∧ Close b v₀ ∧ Close b w₀ then
            ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f else 0 := by
      intro x
      rw [← Equiv.sum_comp (Equiv.addLeft x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₀ _ => ?_
      simp only [Equiv.coe_addLeft, Plaquette.adj_add_iff, Plaquette.near_add_iff,
        mul_ite, mul_zero]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₀ _ => ?_
    split_ifs <;> simp
  rw [hrew]
  refine (Finset.sum_le_sum fun v₀ _ => Finset.sum_le_sum fun w₀ _ => ?_).trans
    (Plaquette.sum_offsets_le b hK_nn)
  split_ifs with h
  · exact hoff_sum h.1 h.2.1 h.2.2
  · exact le_rfl

set_option maxHeartbeats 800000 in
theorem weighted_nearSinglets (hL : 20 * (b + 2) ≤ L) (A : Region d L)
    {r R L_ϕ : ℝ} (hr : (loopLen d.toNat b : ℝ) ≤ r) (hR : 0 < R) (hLϕ : 0 ≤ L_ϕ)
    (ϕ : Sites d L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ)
    (f : Wave d L) :
    let n := (loopLen d.toNat b : ℝ)
    ∑ x, ϕ x ^ 2 * nearSinglets b x f ≤
      (2 * (b:ℝ) + 1)^d.toNat * (2 * (d.toNat:ℝ) * (3 * n^2 *
        ((3/R^2) * weightedKinetic d R ϕ f +
          4 * (n * L_ϕ)^2 * occupation d (thicken d r A) f))) := by
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  let N_len : ℕ := loopLen d.toNat b
  let K_step : ℝ := 3 * (N_len : ℝ) ^ 2 *
    ((3 / R ^ 2) * weightedKinetic d R ϕ f +
      4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f)
  have hK_nn : 0 ≤ K_step := by
    have hk := weightedKinetic_nonneg (d := d) R ϕ f
    have ho : 0 ≤ occupation d (thicken d r A) f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    positivity
  have hoff_sum : ∀ {v₀ w₀ : Sites d L},
      (torusGraph d.toNat L).Adj v₀ w₀ → Close b v₀ → Close b w₀ →
      ∑ x : Sites d L, ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f ≤ K_step := by
    intro v₀ w₀ hvw hv hw
    by_cases hv0 : v₀ = 0
    · subst hv0
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hK_nn
      have h0 : singletIn (x + 0) (x + w₀) (fun η => η x = none) f = 0 :=
        Finset.sum_eq_zero fun η _ => ite_eq_right (by rw [add_zero]; tauto)
      rw [h0, mul_zero]
    by_cases hw0 : w₀ = 0
    · subst hw0
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hK_nn
      have h0 : singletIn (x + v₀) (x + 0) (fun η => η x = none) f = 0 :=
        Finset.sum_eq_zero fun η _ => ite_eq_right (by rw [add_zero]; tauto)
      rw [h0, mul_zero]
    obtain ⟨i, j, rt, l_rt, hij, w1, hlen, a1, a2, a3, a4, hir, hi, hj, hrt⟩ :=
      exists_route hd hL hvw hv0 hw0 hv hw
    have hsym : ∀ p q, (torusGraph d.toNat L).Adj p q → (torusGraph d.toNat L).Adj q p :=
      fun _ _ h => h.symm
    have hW1 := isWalk_loop hsym w1 a1 a2 a3 a4
    have hW2 := isWalk_loop hsym w1 a4.symm a3.symm a2.symm a1.symm
    have hN1 : (loop 0 l_rt i j rt).length ≤ N_len := by
      dsimp only [N_len]; rw [length_loop, loopLen]; omega
    have hN2 : (loop 0 l_rt rt j i).length ≤ N_len := by
      dsimp only [N_len]; rw [length_loop, loopLen]; omega
    have hN1' : ((loop 0 l_rt i j rt).length : ℝ) ≤ N_len := by exact_mod_cast hN1
    have hN2' : ((loop 0 l_rt rt j i).length : ℝ) ≤ N_len := by exact_mod_cast hN2
    have each : ∀ x : Sites d L,
        ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f ≤
        (N_len : ℝ) *
          (2 * (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt i j rt).map (x + ·))) +
           (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt rt j i).map (x + ·)))) := by
      intro x
      have h0 : singletIn (x + v₀) (x + w₀) (fun η => η x = none) f =
          singletIn (x + i) (x + j) (fun η => η x = none) f := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact singletIn_symm _ _ _ _
      have inj : Function.Injective (x + · : Sites d L → Sites d L) := add_right_injective x
      have hnot : ∀ {z}, z ∉ 0 :: l_rt → x + z ∉ (x + 0) :: l_rt.map (x + ·) := by
        intro z hz hin
        rw [← List.map_cons (f := (x + ·)), List.mem_map_of_injective inj] at hin
        exact hz hin
      have hrt0 : rt ≠ 0 := fun h => hrt (h ▸ List.mem_cons_self)
      have e1 := loop_map (x + ·) 0 l_rt i j rt
      have e2 := loop_map (x + ·) 0 l_rt rt j i
      rw [h0]
      have main := singletIn_le_of_loops (stdSign _) f
        (x := x + 0) (i := x + i) (j := x + j) (k := x + rt)
        (l₁ := loop (x + 0) (l_rt.map (x + ·)) (x + i) (x + j) (x + rt))
        (l₂ := loop (x + 0) (l_rt.map (x + ·)) (x + rt) (x + j) (x + i))
        (n := N_len)
        (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
        (walkLast_loop ..) (walkLast_loop ..)
        (walkPerm_loop (hnot hi) (hnot hj) (hnot hrt) (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1))
        (walkPerm_loop (hnot hrt) (hnot hj) (hnot hi) (inj.ne a3.1.symm) (inj.ne hir.symm)
          (inj.ne a2.1.symm))
        (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1) (inj.ne hrt0) (by simp [loop])
        (fun y hy => mem_loop_symm hy)
      rw [e1, e2] at main
      have main' : singletIn (x + i) (x + j) (fun η => η x = none) f ≤
          (N_len : ℝ) *
            (2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt i j rt)) +
             pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt rt j i))) := by
        simpa only [add_zero] using main
      have hm := mul_le_mul_of_nonneg_left main' (sq_nonneg (ϕ x))
      linarith [show ϕ x ^ 2 * ((N_len : ℝ) *
          (2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt i j rt)) +
           pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt rt j i)))) =
        (N_len : ℝ) *
          (2 * (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt i j rt))) +
           (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt rt j i)))) by ring]
    have hd0_zero : (torusMaxDist (0 : Sites d L) 0 : ℝ) = 0 := by simp [torusMaxDist]
    have hz0_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + 0)| ≤ ((0 : ℕ) : ℝ) * L_ϕ := fun _ => by
      rw [add_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    have hk_nn := weightedKinetic_nonneg (d := d) R ϕ f
    have ho_nn : 0 ≤ occupation d (thicken d r A) f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have t1 : ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt i j rt).map (x + ·)) ≤
        (N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
          4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f) := by
      refine (sum_phi_sq_pathCost_le A (r := r) hR hLϕ ϕ hsupp hlip 0 hW1 hz0_lip
        (by rw [hd0_zero, zero_add]; exact hN1'.trans hr) f).trans ?_
      simp only [Nat.zero_add]
      have hlen1 : ((loop 0 l_rt i j rt).length : ℝ) * L_ϕ ≤ (N_len : ℝ) * L_ϕ :=
        mul_le_mul_of_nonneg_right hN1' hLϕ
      have hsq1 : (((loop 0 l_rt i j rt).length : ℝ) * L_ϕ) ^ 2 ≤ ((N_len : ℝ) * L_ϕ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlen1 2
      refine mul_le_mul hN1' (add_le_add le_rfl ?_) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) ho_nn
    have t2 : ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt rt j i).map (x + ·)) ≤
        (N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
          4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f) := by
      refine (sum_phi_sq_pathCost_le A (r := r) hR hLϕ ϕ hsupp hlip 0 hW2 hz0_lip
        (by rw [hd0_zero, zero_add]; exact hN2'.trans hr) f).trans ?_
      simp only [Nat.zero_add]
      have hlen2 : ((loop 0 l_rt rt j i).length : ℝ) * L_ϕ ≤ (N_len : ℝ) * L_ϕ :=
        mul_le_mul_of_nonneg_right hN2' hLϕ
      have hsq2 : (((loop 0 l_rt rt j i).length : ℝ) * L_ϕ) ^ 2 ≤ ((N_len : ℝ) * L_ϕ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlen2 2
      refine mul_le_mul hN2' (add_le_add le_rfl ?_) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by norm_num)) ho_nn
    refine (Finset.sum_le_sum fun x _ => each x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (N_len : ℝ) *
          (2 * ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt i j rt).map (x + ·)) +
           ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt rt j i).map (x + ·)))
        ≤ (N_len : ℝ) *
            (2 * ((N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
              4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f)) +
             (N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
              4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f)) := by gcongr
      _ = K_step := by dsimp only [K_step]; ring
  exact weighted_nearSinglets_of_offsets ϕ f hK_nn hoff_sum

end WeakExchange.Reading
