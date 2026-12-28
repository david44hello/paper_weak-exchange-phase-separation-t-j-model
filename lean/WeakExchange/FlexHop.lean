-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexAngleDefs
public import HubbardTexture.Angle.LabelHop
import all HubbardDoping.Body.Bonds
import Mathlib

/-! # Spin amplitudes along long hops -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable [Mesh]

variable {L : ℕ} [NeZero L]

/-- The amplitudes are measurable functions of the label. -/
theorem measurable_amplAt (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (x : T3 L) :
    Measurable fun ω => amplAt l v Y g ω x := measurable_ampl _ _ _

/-- Adding a flipped site is a measurable map of the labels. -/
theorem measurable_addFlip (l : ℕ) (v y : T3 L) : Measurable fun ω => addFlip l v ω y := by
  refine Measurable.of_eval fun I => ?_
  by_cases hI : I = cellIdx l v y
  · subst hI
    simp only [addFlip, Function.update_self]
    have h : Measurable fun B : Finset (T3 L) => insert y B := measurable_from_top
    exact (measurable_fst.comp (measurable_pi_apply _)).prodMk (h.comp (measurable_snd.comp (measurable_pi_apply _)))
  · simp only [addFlip, Function.update_of_ne hI]
    exact measurable_pi_apply I

/-- The amplitudes are square integrable, and so are the amplitudes for the label with one more flipped site. -/
theorem integrable_amplAt (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g)
    (x : T3 L) :
    Integrable (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure _ _) ∧
    ∫ ω, ‖amplAt l v Y g ω x‖ ^ 2 ∂allMeasure _ _ = sqn (g x) ∧
    ∀ y, Integrable (fun ω => ‖amplAt l v Y g (addFlip l v ω y) x‖ ^ 2) (allMeasure _ _) := by
  have h := integral_ampl (cellIdx l v) (insert x Y) (g x) (hg.2 x)
  refine ⟨h.1, h.2, fun y => ?_⟩
  have := isFiniteMeasure_allMeasure (L := L)
  obtain ⟨M, hM⟩ := ampl_bounded (cellIdx l v) (insert x Y) (g x)
  refine Integrable.of_bound (C := M ^ 2)
    (((measurable_amplAt l v Y g x).comp (measurable_addFlip l v y)).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

open Classical in
/-- The energy of a long hop inside a cell between two sites that are not flipped. -/
theorem label_long_hop (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g)
    (x y : T3 L) (hxy : cellIdx l v x = cellIdx l v y) :
    Integrable (fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω y then ‖amplAt l v Y g ω y - amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω x ∧ ¬Flipped l v ω y then ‖amplAt l v Y g ω y - amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      sqn (longHop g x y) := by
  have hm : MeasurableSet {ω : T3 L → Label (T3 L) | ¬Flipped l v ω x ∧ ¬Flipped l v ω y} :=
    measurable_flips fun B => x ∉ B (cellIdx l v x) ∧ y ∉ B (cellIdx l v y)
  by_cases hx : x ∈ Y
  · have hz : g x = 0 := hg.1 x hx
    have h0 : ∀ ω, amplAt l v Y g ω x = 0 := fun ω => by simp [amplAt, ampl, hz]
    have h1 : longHop g x y = g y := by funext σ; simp [longHop, hz]
    simp only [h0, sub_zero, h1]
    exact restricted_ampl_integral (cellIdx l v) (insert y Y) (g y) (hg.2 y) _ hm
  by_cases hy : y ∈ Y
  · have hz : g y = 0 := hg.1 y hy
    have h0 : ∀ ω, amplAt l v Y g ω y = 0 := fun ω => by simp [amplAt, ampl, hz]
    have h1 : sqn (longHop g x y) = sqn (g x) := by
      rw [← sqn_comp_perm (g x) (Equiv.swap x y)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [longHop, hz, Pi.zero_apply, zero_sub, norm_neg]
      rfl
    simp only [h0, zero_sub, norm_neg, h1]
    exact restricted_ampl_integral (cellIdx l v) (insert x Y) (g x) (hg.2 x) _ hm
  have hd : Dummy (insert y Y) (longHop g x y) := by
    intro σ hσ
    have hs := dummy_swap_insert Y x y hx (g x) (hg.2 x) σ hσ
    simp only at hs
    rw [longHop, hg.2 y σ hσ, hs, sub_self]
  have hamp : ∀ ω, ¬Flipped l v ω x ∧ ¬Flipped l v ω y →
      amplAt l v Y g ω y - amplAt l v Y g ω x = ampl (cellIdx l v) (insert y Y) ω (longHop g x y) := by
    rintro ω ⟨h1, h2⟩
    have e := ampl_swap_same_cell (cellIdx l v) Y x y hxy hx hy ω h1 (by rw [hxy]; exact h2) (g x)
    have e2 := ampl_sub_aux (cellIdx l v) (insert y Y) ω (g y) (fun σ => g x (swapCfg x y σ))
    rw [e] at e2
    exact e2.symm
  have heq : (fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω y then ‖amplAt l v Y g ω y - amplAt l v Y g ω x‖ ^ 2
      else 0) = fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω y then
        ‖ampl (cellIdx l v) (insert y Y) ω (longHop g x y)‖ ^ 2 else 0 := by
    funext ω
    by_cases h : ¬Flipped l v ω x ∧ ¬Flipped l v ω y
    · rw [ite_eq_left h, ite_eq_left h, hamp ω h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]
  exact restricted_ampl_integral (cellIdx l v) (insert y Y) (longHop g x y) hd _ hm

end WeakExchange.Flex
