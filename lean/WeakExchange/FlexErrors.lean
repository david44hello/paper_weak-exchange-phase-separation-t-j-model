-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexHop
public import WeakExchange.FlexHops
public import WeakExchange.FlexAngleDefs
public import HubbardTexture.Angle.Errors
import all HubbardTexture.Angle.Errors
import Mathlib

/-! # Integrated in-cell errors on arbitrary coordinate intervals -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable [Mesh]

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma flipped_addFlip_of_ne (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) {y z : T3 L} (h : z ≠ y) :
    Flipped l v (addFlip l v ω y) z ↔ Flipped l v ω z := by
  unfold Flipped addFlip
  by_cases hc : cellIdx l v z = cellIdx l v y
  · rw [hc, Function.update_self]
    simp [h]
  · rw [Function.update_of_ne hc]

open Classical in
/-- The sum over the labels without the flipped site `y`, for a function of the label with this site. -/
lemma shift_le (l : ℕ) (v y : T3 L) (φ : (T3 L → Label (T3 L)) → ℝ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : Integrable φ (allMeasure _ _)) :
    Integrable (fun ω => if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) ∂allMeasure _ _ ≤ ∫ ω, φ ω ∂allMeasure _ _ := by
  have hm : MeasurableSet {ω : T3 L → Label (T3 L) | Flipped l v ω y} :=
    measurable_flips fun B => y ∈ B (cellIdx l v y)
  have hi : Integrable (fun ω => if Flipped l v ω y then φ ω else 0) (allMeasure _ _) := hφ.indicator hm
  obtain ⟨h1, h2⟩ := label_shift l v y φ h0 hi
  refine ⟨h1, h2.le.trans (integral_mono hi hφ fun ω => ?_)⟩
  simp only
  split_ifs
  · exact le_rfl
  · exact h0 ω

open Classical in
/-- **Corollary D.2 (a)** for fixed positions of the other holes. -/
lemma integral_errPair_le {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errPair ρ l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _ ≤ ∑ u ∈ offBox ρ, ∑ x, sqn (longHop g x (x + tor3 u)) := by
  have each : ∀ x x' : T3 L,
      Integrable (fun ω => if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
        ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
        ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        if Near ρ x x' then sqn (longHop g x x') else 0 := by
    intro x x'
    by_cases hc : cellIdx l v x = cellIdx l v x'
    · by_cases hn : Near ρ x x'
      · simp only [hc, hn, true_and, ite_true]
        exact label_long_hop l v Y g hg x x' hc
      · simp [hn]
    · simp only [hc, false_and, ite_false, integral_zero]
      refine ⟨integrable_zero _ _ _, ?_⟩
      split_ifs
      · exact walk_sqn_nonneg _
      · exact le_rfl
  have hi : ∀ x ∈ (Finset.univ : Finset (T3 L)), Integrable (fun ω => ∑ x', if cellIdx l v x = cellIdx l v x' ∧
      Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _) := fun x _ => integrable_finsetSum _ fun x' _ => (each x x').1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold errPair
  rw [integral_finsetSum _ hi, Finset.sum_comm (s := offBox ρ)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun x' _ => (each x x').1]
  exact (Finset.sum_le_sum fun x' _ => (each x x').2).trans
    (sum_near_le ρ x (fun x' => sqn (longHop g x x')) fun _ => walk_sqn_nonneg _)

open Classical in

/-- The dipoles for fixed positions of the other holes. -/
lemma integral_errDip_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errDip l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errDip l v Y g a ω ∂allMeasure _ _ ≤ ∑ x, sqn (longHop g x (x + tor3 (Pi.single a 2))) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hee : (ee a : T3 L) ≠ 0 := by
    intro h
    have := congrFun h a
    simp at this
  have each : ∀ s : T3 L,
      Integrable (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
        cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
        ‖dipM l v Y g ω a s‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
        cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
        ‖dipM l v Y g ω a s‖ ^ 2 else 0) ∂allMeasure _ _ ≤ sqn (longHop g (s - ee a) (s + ee a)) := by
    intro s
    by_cases hc : cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s
    · obtain ⟨h1, h2⟩ := label_long_hop l v Y g hg (s - ee a) (s + ee a) (hc.2.trans hc.1.symm)
      obtain ⟨h3, h4⟩ := shift_le l v s (fun ω => if ¬Flipped l v ω (s - ee a) ∧ ¬Flipped l v ω (s + ee a) then
        ‖amplAt l v Y g ω (s + ee a) - amplAt l v Y g ω (s - ee a)‖ ^ 2 else 0)
        (fun ω => by split_ifs <;> positivity) h1
      have e1 : s - ee a ≠ s := by simp
      have e2 : s + ee a ≠ s := by simp
      have heq : (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
          cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
          ‖dipM l v Y g ω a s‖ ^ 2 else 0) = fun ω => if ¬Flipped l v ω s then
            (if ¬Flipped l v (addFlip l v ω s) (s - ee a) ∧ ¬Flipped l v (addFlip l v ω s) (s + ee a) then
              ‖amplAt l v Y g (addFlip l v ω s) (s + ee a) - amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0)
            else 0 := by
        funext ω
        simp only [flipped_addFlip_of_ne l v ω e1, flipped_addFlip_of_ne l v ω e2, hc.1, hc.2, true_and, dipM]
        by_cases q1 : Flipped l v ω s <;> by_cases q2 : Flipped l v ω (s + ee a) <;>
          by_cases q3 : Flipped l v ω (s - ee a) <;> simp [q1, q2, q3]
      rw [heq]
      exact ⟨h3, h4.trans h2⟩
    · have heq : (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
          cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
          ‖dipM l v Y g ω a s‖ ^ 2 else 0) = fun _ => 0 := by
        funext ω
        exact ite_eq_right fun h => hc ⟨h.2.1, h.2.2.1⟩
      rw [heq]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact walk_sqn_nonneg _⟩
  refine ⟨integrable_finsetSum _ fun s _ => (each s).1, ?_⟩
  unfold errDip
  rw [integral_finsetSum _ fun s _ => (each s).1]
  refine (Finset.sum_le_sum fun s _ => (each s).2).trans (le_of_eq ?_)
  rw [← Equiv.sum_comp (Equiv.addRight (ee a : T3 L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : x + ee a + ee a = x + tor3 (Pi.single a 2) := by
    rw [tor3_single, add_assoc, ← Pi.single_add]
    norm_num
  simp only [Equiv.coe_addRight, add_sub_cancel_right, e]

/-- The flipped spin next to the hole. -/
theorem self_sum {L : ℕ} [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errSelf l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errSelf l v Y g a ω ∂allMeasure _ _ ≤ ∑ x, sqn (g x) := by
  classical
  have each := fun s : T3 L => shift_le l v s (fun ω => ‖amplAt l v Y g ω (s - ee a)‖ ^ 2) (fun ω => sq_nonneg _)
    (integrable_amplAt l v Y g hg (s - ee a)).1
  have hi := fun s (_ : s ∈ (Finset.univ : Finset (T3 L))) => (each s).1
  unfold errSelf
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum fun s _ => (each s).2).trans (le_of_eq ?_)
  refine (Finset.sum_congr rfl fun s _ => (integrable_amplAt l v Y g hg (s - ee a)).2.1).trans ?_
  exact Equiv.sum_comp (Equiv.subRight (ee a : T3 L)) fun x => sqn (g x)

end WeakExchange.Flex
