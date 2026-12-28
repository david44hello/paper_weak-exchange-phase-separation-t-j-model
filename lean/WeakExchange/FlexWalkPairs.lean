-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexWalk
public import WeakExchange.FixedWeakLoops
import all WeakExchange.FixedWeakLoops
import Mathlib

/-! # Wall-restricted singlets on variable intervals -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

variable [Mesh]

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardDoping.Loops
open HubbardTexture (T3 ee)
open scoped BigOperators

open WeakExchange.FixedWeak
open Classical in
private lemma wall_pairE_ordered {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ)
    {u u' : Fin 3 → ℤ}
    (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
    (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0)
    (hord : (u (axisB a) ≠ u' (axisB a) ∨ u (axisC a) ≠ u' (axisC a)) ∨ u' a < u a) :
    (∑ x : T3 L,
      if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
      else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)) ≤
    wallPairConst * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  have hl1 : 1 ≤ l := by omega
  let s' : Fin 3 → ℤ := u' + Pi.single a 1
  let p : Fin 3 → ℤ := s'
  let q : Fin 3 → ℤ := s' + Pi.single a (-1)
  let r' : Fin 3 → ℤ := s' + Pi.single a (-1) + Pi.single (axisB a) 1
  let R_of (i : Fin l) := Classical.choice (exists_shelf_route hl1 a i hu hu' hu0 hu'0 hord)
  let Γ₁ (i : Fin l) : List (Fin 3 → ℤ) := loop 0 (R_of i).l p q r'
  let Γ₂ (i : Fin l) : List (Fin 3 → ℤ) := loop 0 (R_of i).l r' q p
  have hu'a := abs_le.mp (hu' a)
  have hu'b := abs_le.mp (hu' (axisB a))
  have hu'c := abs_le.mp (hu' (axisC a))
  have hjk : a ≠ axisB a := (axis_ne a).1
  have h2BL : 2 * (6 * l) < L := by omega
  have huB : ∀ j, |u j| ≤ ((6 * l : ℕ) : ℤ) := fun j =>
    (hu j).trans (by push_cast; omega)
  have hu'B : ∀ j, |u' j| ≤ ((6 * l : ℕ) : ℤ) := fun j =>
    (hu' j).trans (by push_cast; omega)
  have hsB : ∀ j, |s' j| ≤ ((6 * l : ℕ) : ℤ) := by
    have hne := axis_ne a
    intro j
    rcases axis_cases a j with hj | hj | hj
    · rw [hj]; dsimp [s']; rw [Pi.single_eq_same]
      push_cast at hu'a ⊢; rw [abs_le]; constructor <;> omega
    · rw [hj]; dsimp [s']; rw [Pi.single_eq_of_ne hne.1.symm, add_zero]
      exact hu'B _
    · rw [hj]; dsimp [s']; rw [Pi.single_eq_of_ne hne.2.1.symm, add_zero]
      exact hu'B _
  have hq_eq : q = u' := by
    dsimp [q, s']
    rw [add_assoc, ← Pi.single_add]
    simp
  have hqB : ∀ j, |q j| ≤ ((6 * l : ℕ) : ℤ) := by rw [hq_eq]; exact hu'B
  have hr_eq : r' = u' + Pi.single (axisB a) 1 := by
    dsimp [r']
    change q + Pi.single (axisB a) 1 = _
    rw [hq_eq]
  have hrB : ∀ j, |r' j| ≤ ((6 * l : ℕ) : ℤ) := by
    have hne := axis_ne a
    rw [hr_eq]
    intro j
    rcases axis_cases a j with hj | hj | hj
    · rw [hj, Pi.add_apply, Pi.single_eq_of_ne hne.1, add_zero]
      exact hu'B _
    · rw [hj, Pi.add_apply, Pi.single_eq_same]
      push_cast at hu'b ⊢; rw [abs_le]; constructor <;> omega
    · rw [hj, Pi.add_apply, Pi.single_eq_of_ne hne.2.2.symm, add_zero]
      exact hu'B _
  have hwB_of : ∀ (i : Fin l), ∀ w ∈ (0 : Fin 3 → ℤ) :: (R_of i).l,
      ∀ j, |w j| ≤ ((6 * l : ℕ) : ℤ) := by
    intro i w hw j
    have hi_lt := i.2
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    · have ha_bd := (R_of i).box_a w hw
      have hbc_bd := (R_of i).box_bc w hw
      rcases axis_cases a j with hj | hj | hj
      · rw [hj, abs_le]; push_cast at ha_bd ⊢; constructor <;> omega
      · rw [hj]; exact hbc_bd.1.trans (by push_cast; omega)
      · rw [hj]; exact hbc_bd.2.trans (by push_cast; omega)
  let n_loop : ℕ := 390 * l
  have hn_loop : ∀ i : Fin l, 2 * (R_of i).l.length + 4 ≤ n_loop := by
    intro i
    have hle := (R_of i).len_le
    dsimp [n_loop]; omega
  -- Each height `i : Fin l` gives an integer loop walk and pointwise `pairE` bound
  have hpt : ∀ (i : Fin l) (x : T3 L),
      pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x) ≤
        ((n_loop : ℝ) / 4) *
          (hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
              ((Γ₁ i).map (fun w => x + Plaquette.toTorus w)) +
            hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
              ((Γ₂ i).map (fun w => x + Plaquette.toTorus w))) := by
    intro i x
    exact pairE_le_of_intCorner (B_box := 6 * l) (n := n_loop) h2BL
      hjk (Or.inr rfl) (Or.inl rfl)
      (R_of i).walk (hn_loop i) (R_of i).last_eq (R_of i).perm_s (R_of i).perm_r
      huB hu'B (hwB_of i) hsB hqB hrB h x
  have hwalk₁ : ∀ i : Fin l, IsWalk IntStep 0 (Γ₁ i) := by
    intro i
    have hlast := (R_of i).last_eq
    have a1 : IntStep (walkLast 0 (R_of i).l) p := by
      rw [hlast]; exact intStep_symm (intStep_add s' (axisB a) (Or.inl rfl))
    have a2 : IntStep p q := intStep_add s' a (Or.inr rfl)
    have a3 : IntStep q r' := intStep_add q (axisB a) (Or.inl rfl)
    have a4 : IntStep r' (walkLast 0 (R_of i).l) := by
      rw [hlast, hr_eq]
      have heq : u' + Pi.single a 1 + Pi.single (axisB a) 1 =
          (u' + Pi.single (axisB a) 1) + Pi.single a 1 := by abel
      rw [heq]
      exact intStep_add _ a (Or.inl rfl)
    exact isWalk_loop (fun _ _ hs => intStep_symm hs) (R_of i).walk a1 a2 a3 a4
  have hwalk₂ : ∀ i : Fin l, IsWalk IntStep 0 (Γ₂ i) := by
    intro i
    have hlast := (R_of i).last_eq
    have a1 : IntStep (walkLast 0 (R_of i).l) p := by
      rw [hlast]; exact intStep_symm (intStep_add s' (axisB a) (Or.inl rfl))
    have a2 : IntStep p q := intStep_add s' a (Or.inr rfl)
    have a3 : IntStep q r' := intStep_add q (axisB a) (Or.inl rfl)
    have a4 : IntStep r' (walkLast 0 (R_of i).l) := by
      rw [hlast, hr_eq]
      have heq : u' + Pi.single a 1 + Pi.single (axisB a) 1 =
          (u' + Pi.single (axisB a) 1) + Pi.single a 1 := by abel
      rw [heq]
      exact intStep_add _ a (Or.inl rfl)
    exact isWalk_loop (fun _ _ hs => intStep_symm hs) (R_of i).walk
      (intStep_symm a4) (intStep_symm a3) (intStep_symm a2) (intStep_symm a1)
  -- Properties of the vertex lists `0 :: Γ₁ i` and `0 :: Γ₂ i`
  let F₁ (i : Fin l) : List (Fin 3 → ℤ) := (0 : Fin 3 → ℤ) :: Γ₁ i
  let F₂ (i : Fin l) : List (Fin 3 → ℤ) := (0 : Fin 3 → ℤ) :: Γ₂ i
  have hF₁_len : ∀ i : Fin l, (F₁ i).length ≤ 391 * l := by
    intro i
    dsimp [F₁, Γ₁]
    rw [length_loop]
    have := (R_of i).len_le
    omega
  have hF₂_len : ∀ i : Fin l, (F₂ i).length ≤ 391 * l := by
    intro i
    dsimp [F₂, Γ₂]
    rw [length_loop]
    have := (R_of i).len_le
    omega
  have hdom_mem : ∀ (i : Fin l) (w : Fin 3 → ℤ),
      (w ∈ F₁ i ∨ w ∈ F₂ i) →
      -((4 * l : ℕ) : ℤ) ≤ w a ∧ w a < ((6 * l : ℕ) : ℤ) := by
    intro i w hmem
    have hmem₁ : w ∈ F₁ i := by
      rcases hmem with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_loop_symm h2')
    have hi_lt := i.2
    rcases List.mem_cons.mp hmem₁ with rfl | hloop
    · simp; omega
    · dsimp [Γ₁, loop] at hloop
      rcases List.mem_append.mp hloop with hRl | hrest
      · have hba := (R_of i).box_a w hRl
        push_cast at hba ⊢; omega
      · simp only [List.mem_cons] at hrest
        rcases hrest with rfl | rfl | rfl | hlast_w | hback
        · dsimp [p, s']
          rw [Pi.single_eq_same]
          push_cast at hu'a ⊢; omega
        · rw [hq_eq]; push_cast at hu'a ⊢; omega
        · rw [hr_eq, Pi.add_apply, Pi.single_eq_of_ne (axis_ne a).1, add_zero]
          push_cast at hu'a ⊢; omega
        · subst hlast_w
          rcases List.mem_cons.mp (walkLast_mem 0 (R_of i).l) with heq0 | hRl
          · rw [heq0]; simp; omega
          · have hba := (R_of i).box_a _ hRl
            push_cast at hba ⊢; omega
        · rcases List.mem_cons.mp (mem_of_mem_walkBack hback) with rfl | hRl
          · simp; omega
          · have hba := (R_of i).box_a w hRl
            push_cast at hba ⊢; omega
  have hite1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have hoff₁ : ∀ (i : Fin l) (η : ℤ),
      η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) → η ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) →
      (F₁ i).countP (fun w => decide (w a = η)) ≤ 36 := by
    intro i η h1 h2
    have h1' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) := h1
    have h2' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) + 1 := by
      intro he; apply h2; push_cast at he ⊢; omega
    have hR := (R_of i).off_count η h1' h2'
    have hwb := countP_walkBack_le (fun w : Fin 3 → ℤ => decide (w a = η)) 0 (R_of i).l
    dsimp [F₁, Γ₁, loop]
    simp only [List.countP_cons, List.countP_append]
    simp only [List.countP_cons] at hwb
    have b0 := hite1 (decide ((0 : Fin 3 → ℤ) a = η))
    have b1 := hite1 (decide (p a = η))
    have b2 := hite1 (decide (q a = η))
    have b3 := hite1 (decide (r' a = η))
    have b4 := hite1 (decide (walkLast 0 (R_of i).l a = η))
    omega
  have hoff₂ : ∀ (i : Fin l) (η : ℤ),
      η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) → η ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) →
      (F₂ i).countP (fun w => decide (w a = η)) ≤ 36 := by
    intro i η h1 h2
    have h1' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) := h1
    have h2' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) + 1 := by
      intro he; apply h2; push_cast at he ⊢; omega
    have hR := (R_of i).off_count η h1' h2'
    have hwb := countP_walkBack_le (fun w : Fin 3 → ℤ => decide (w a = η)) 0 (R_of i).l
    dsimp [F₂, Γ₂, loop]
    simp only [List.countP_cons, List.countP_append]
    simp only [List.countP_cons] at hwb
    have b0 := hite1 (decide ((0 : Fin 3 → ℤ) a = η))
    have b1 := hite1 (decide (r' a = η))
    have b2 := hite1 (decide (q a = η))
    have b3 := hite1 (decide (p a = η))
    have b4 := hite1 (decide (walkLast 0 (R_of i).l a = η))
    omega
  -- Average the wall-restricted `pairE` sum over the `l` shelf heights `i : Fin l`
  let S_wall : ℝ := ∑ x : T3 L,
    if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
    else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)
  let K_tot : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hsum_F₁ :
      (∑ i : Fin l, ∑ x : T3 L,
        if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
        else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
          ((Γ₁ i).map (fun w => x + Plaquette.toTorus w))) ≤
      (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
    calc
      _ ≤ ∑ i : Fin l, 2 * ∑ z : T3 L,
            (((F₁ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) :=
          Finset.sum_le_sum fun i _ => hPathCost_intWalk_wall_sum l v a h (hwalk₁ i)
      _ = 2 * ∑ z : T3 L,
            ((∑ i : Fin l, (F₁ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ 2 * ∑ z : T3 L,
            ((10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) zero_le_two
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact_mod_cast wall_countP_sum_le hl1 (by omega) v a (z a) F₁ hF₁_len
            (fun i w hw => hdom_mem i w (Or.inl hw)) hoff₁
      _ = (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
          dsimp [K_tot]
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
  have hsum_F₂ :
      (∑ i : Fin l, ∑ x : T3 L,
        if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
        else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
          ((Γ₂ i).map (fun w => x + Plaquette.toTorus w))) ≤
      (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
    calc
      _ ≤ ∑ i : Fin l, 2 * ∑ z : T3 L,
            (((F₂ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) :=
          Finset.sum_le_sum fun i _ => hPathCost_intWalk_wall_sum l v a h (hwalk₂ i)
      _ = 2 * ∑ z : T3 L,
            ((∑ i : Fin l, (F₂ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ 2 * ∑ z : T3 L,
            ((10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) zero_le_two
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact_mod_cast wall_countP_sum_le hl1 (by omega) v a (z a) F₂ hF₂_len
            (fun i w hw => hdom_mem i w (Or.inr hw)) hoff₂
      _ = (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
          dsimp [K_tot]
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
  have hmul_l : (l : ℝ) * S_wall ≤
      (l : ℝ) * (wallPairConst * (l : ℝ) * K_tot) := by
    have hlhs : (l : ℝ) * S_wall = ∑ _i : Fin l, S_wall := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs]
    calc
      (∑ i : Fin l, S_wall)
        ≤ ∑ i : Fin l, ((n_loop : ℝ) / 4) *
            ((∑ x : T3 L,
              if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₁ i).map (fun w => x + Plaquette.toTorus w))) +
             (∑ x : T3 L,
              if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₂ i).map (fun w => x + Plaquette.toTorus w)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [S_wall]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hc : Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a)
          · simp [hc]
          · simp only [ite_eq_right hc]
            exact hpt i x
      _ = ((n_loop : ℝ) / 4) *
            ((∑ i : Fin l, ∑ x : T3 L,
              if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₁ i).map (fun w => x + Plaquette.toTorus w))) +
             (∑ i : Fin l, ∑ x : T3 L,
              if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₂ i).map (fun w => x + Plaquette.toTorus w)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ((n_loop : ℝ) / 4) *
            ((2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot +
             (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hsum_F₁ hsum_F₂) (by positivity)
      _ ≤ (l : ℝ) * (wallPairConst * (l : ℝ) * K_tot) :=
          le_of_eq (by dsimp [n_loop, wallPairConst]; push_cast; ring)
  exact le_of_mul_le_mul_left hmul_l hl_pos

open Classical in
/-- Fixed-shift wall singlet bound: summing `pairE (x + u) (x + u') (h x)` over wall sites
`cellIdx l v x ≠ cellIdx l v (x + ee a)` gains a factor `1 / l` relative to the full torus sum,
costing `O(l) * K(h)` instead of `O(l²) * K(h)` for every translation `v` and arbitrary `h`. -/
theorem wall_pairE_offsets_le {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ)
    {u u' : Fin 3 → ℤ}
    (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
    (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0) (hne : u ≠ u') :
    (∑ x : T3 L,
      if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
      else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)) ≤
    wallPairConst * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  by_cases hbc : u (axisB a) ≠ u' (axisB a) ∨ u (axisC a) ≠ u' (axisC a)
  · exact wall_pairE_ordered hl hL v a h hu hu' hu0 hu'0 (Or.inl hbc)
  · push Not at hbc
    have ha_ne : u a ≠ u' a := by
      intro ha_eq
      apply hne
      rw [← mkPt_self a u, ← mkPt_self a u', ha_eq, hbc.1, hbc.2]
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · have hswap :
          (∑ x : T3 L,
            if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
            else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)) =
          (∑ x : T3 L,
            if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
            else pairE (x + Plaquette.toTorus u') (x + Plaquette.toTorus u) (h x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pairE_symm]
      rw [hswap]
      exact wall_pairE_ordered hl hL v a h hu' hu hu'0 hu0 (Or.inr hlt)
    · exact wall_pairE_ordered hl hL v a h hu hu' hu0 hu'0 (Or.inr hgt)

open Classical in
/-- Wall-restricted `sitePairs` sum for an arbitrary one-hole family `h`, gaining a factor `1 / l`:
bounded by `729 * wallPairConst * l * K(h)`. -/
theorem wall_sitePairs_le {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ) :
    (∑ x : T3 L,
      if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
      else sitePairs l Y x (x + ee a) (h x)) / (l : ℝ) ^ 3 ≤
    (729 * wallPairConst) * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  let u_a : Fin 3 → ℤ := Pi.single a 1
  have hu_eq : (Plaquette.toTorus u_a : T3 L) = ee a := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [Plaquette.toTorus, u_a, ee]
    · simp [Plaquette.toTorus, u_a, ee, hja]
  have hu_bd : ∀ j, |u_a j| ≤ ((4 * l : ℕ) : ℤ) := by
    intro j
    by_cases hja : j = a
    · subst hja; simp [u_a]; omega
    · simp [u_a, hja]
  let K_tot : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z)
  have hK0 : 0 ≤ K_tot :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase : 0 ≤ wallPairConst * (l : ℝ) * K_tot := by
    have := wallPairConst_pos; positivity
  have hl3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := by
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hnum :
      (∑ x : T3 L,
        if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
        else sitePairs l Y x (x + ee a) (h x)) ≤
      (729 * (l : ℝ) ^ 3) * (wallPairConst * (l : ℝ) * K_tot) := by
    calc
      _ = ∑ x : T3 L,
            if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
            else sitePairs l Y x (x + Plaquette.toTorus u_a) (h x) := by
          simp_rw [hu_eq]
      _ ≤ ∑ x : T3 L, ∑ idx : boxOffsets l,
            if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
            else (if u_a ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u_a ≠ boxOffset l idx then
              pairE (x + Plaquette.toTorus u_a) (x + Plaquette.toTorus (boxOffset l idx)) (h x)
              else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hc : Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a)
          · simp [hc]
          · simp only [ite_eq_right hc]
            exact sitePairs_le_boxOffsets l Y x u_a (h x)
      _ = ∑ idx : boxOffsets l,
            if u_a ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u_a ≠ boxOffset l idx then
              (∑ x : T3 L,
                if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
                else pairE (x + Plaquette.toTorus u_a)
                  (x + Plaquette.toTorus (boxOffset l idx)) (h x))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hcond : u_a ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u_a ≠ boxOffset l idx
          · simp [hcond]
          · simp [hcond]
      _ ≤ ∑ _idx : boxOffsets l, (wallPairConst * (l : ℝ) * K_tot) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          split_ifs with hcond
          · exact wall_pairE_offsets_le hl hL v a h hu_bd (boxOffset_bound l idx)
              hcond.1 hcond.2.1 hcond.2.2
          · exact hbase
      _ = (Fintype.card (boxOffsets l) : ℝ) * (wallPairConst * (l : ℝ) * K_tot) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (729 * (l : ℝ) ^ 3) * (wallPairConst * (l : ℝ) * K_tot) :=
          mul_le_mul_of_nonneg_right (boxOffsets_card l (by omega)) hbase
  calc
    _ ≤ ((729 * (l : ℝ) ^ 3) * (wallPairConst * (l : ℝ) * K_tot)) / (l : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hnum hl3_pos.le
    _ = (729 * wallPairConst) * (l : ℝ) * K_tot := by
        field_simp [hl3_pos.ne']

open Classical in
/-- Wall-restricted `nearPairs` sum for an arbitrary one-hole family `h`, gaining a factor `1 / l`:
bounded by `729² * wallPairConst * l * K(h)`. -/
theorem wall_nearPairs_le {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ) :
    (∑ x : T3 L,
      if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
      else nearPairs l Y x (h x)) / (l : ℝ) ^ 6 ≤
    (531441 * wallPairConst) * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  let K_tot : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z)
  have hK0 : 0 ≤ K_tot :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase : 0 ≤ wallPairConst * (l : ℝ) * K_tot := by
    have := wallPairConst_pos; positivity
  have hl6_pos : (0 : ℝ) < (l : ℝ) ^ 6 := by
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hcard1 := boxOffsets_card l (by omega)
  have hcard0 : (0 : ℝ) ≤ Fintype.card (boxOffsets l) := Nat.cast_nonneg _
  have hcard2 :
      (Fintype.card (boxOffsets l) : ℝ) * (Fintype.card (boxOffsets l) : ℝ) ≤
        531441 * (l : ℝ) ^ 6 := by
    calc
      (Fintype.card (boxOffsets l) : ℝ) * (Fintype.card (boxOffsets l) : ℝ)
        ≤ (729 * (l : ℝ) ^ 3) * (729 * (l : ℝ) ^ 3) :=
          mul_le_mul hcard1 hcard1 hcard0 (by positivity)
      _ = 531441 * (l : ℝ) ^ 6 := by ring
  have hnum :
      (∑ x : T3 L,
        if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
        else nearPairs l Y x (h x)) ≤
      (531441 * (l : ℝ) ^ 6) * (wallPairConst * (l : ℝ) * K_tot) := by
    calc
      _ ≤ ∑ x : T3 L, ∑ idx₁ : boxOffsets l, ∑ idx₂ : boxOffsets l,
            if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
            else (if boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧
                boxOffset l idx₁ ≠ boxOffset l idx₂ then
              pairE (x + Plaquette.toTorus (boxOffset l idx₁))
                (x + Plaquette.toTorus (boxOffset l idx₂)) (h x)
              else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hc : Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a)
          · simp [hc]
          · simp only [ite_eq_right hc]
            exact nearPairs_le_boxOffsets l Y x (h x)
      _ = ∑ idx₁ : boxOffsets l, ∑ idx₂ : boxOffsets l,
            if boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧
                boxOffset l idx₁ ≠ boxOffset l idx₂ then
              (∑ x : T3 L,
                if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
                else pairE (x + Plaquette.toTorus (boxOffset l idx₁))
                  (x + Plaquette.toTorus (boxOffset l idx₂)) (h x))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx₂ _ => ?_
          by_cases hcond :
              boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧
                boxOffset l idx₁ ≠ boxOffset l idx₂
          · simp [hcond]
          · simp [hcond]
      _ ≤ ∑ _idx₁ : boxOffsets l, ∑ _idx₂ : boxOffsets l, (wallPairConst * (l : ℝ) * K_tot) := by
          refine Finset.sum_le_sum fun idx₁ _ => Finset.sum_le_sum fun idx₂ _ => ?_
          split_ifs with hcond
          · exact wall_pairE_offsets_le hl hL v a h
              (boxOffset_bound l idx₁) (boxOffset_bound l idx₂)
              hcond.1 hcond.2.1 hcond.2.2
          · exact hbase
      _ = ((Fintype.card (boxOffsets l) : ℝ) * (Fintype.card (boxOffsets l) : ℝ)) *
            (wallPairConst * (l : ℝ) * K_tot) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (531441 * (l : ℝ) ^ 6) * (wallPairConst * (l : ℝ) * K_tot) :=
          mul_le_mul_of_nonneg_right hcard2 hbase
  calc
    _ ≤ ((531441 * (l : ℝ) ^ 6) * (wallPairConst * (l : ℝ) * K_tot)) / (l : ℝ) ^ 6 :=
        div_le_div_of_nonneg_right hnum hl6_pos.le
    _ = (531441 * wallPairConst) * (l : ℝ) * K_tot := by
        field_simp [hl6_pos.ne']

end WeakExchange.Flex
