-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexHops
import all WeakExchange.FlexHops
import all HubbardTexture.Flip.Hops
import Mathlib

/-! # The in-cell energy on a rectangular mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable [Mesh]

open Finset (sum_congr mem_insert_self mem_insert_of_mem sum_add_distrib mul_sum mem_map_equiv mem_insert mem_filter map_insert mem_univ sum_eq_zero)

variable {L : ℕ} [NeZero L]

open Classical in
/-- **Proposition 4.4**, for fixed positions `Y` of the other holes. The energy of the hops inside the cells is at least the
free energy without `(1 - δ) κ₀` times the dipole energy, plus `(1 - δ) α₃ G`. -/
theorem prop_4_4 (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => dipE b l v Y ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => gradM b l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y g ω)) ∂allMeasure _ _ +
        (1 - δ) * alpha3 * ∫ ω, gradM b l v Y g ω ∂allMeasure _ _ ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0 := by
 have key : ∀ a x, Integrable (fun ω => hhP1 l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
   Integrable (fun ω => hhQ l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
   (if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
    ∫ ω, hhP1 l v Y g a x ω ∂allMeasure (T3 L) (T3 L) + ∫ ω, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
  intro a x
  by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
  ·have e : (fun ω => hhQ l v Y g a x ω) = fun ω => hV l v Y g x (x + ee a) ω := funext fun ω => if_pos hx
   rw [e, if_pos hx]
   exact in_cell_identity l hl (by omega) v Y g hg a x hx
  ·have e : (fun ω => hhQ l v Y g a x ω) = fun _ => 0 := funext fun ω => if_neg hx
   have e' : (fun ω => hhP1 l v Y g a x ω) = fun _ => 0 := funext fun ω => if_neg fun h => hx h.1
   rw [e, e', if_neg hx, integral_zero, add_zero]
   exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, rfl⟩
 have hsum : ∀ F : Fin 3 → T3 L → LL L → ℝ, (∀ a x, Integrable (fun ω => F a x ω) (allMeasure (T3 L) (T3 L))) →
   Integrable (fun ω => ∑ a, ∑ x, F a x ω) (allMeasure (T3 L) (T3 L)) ∧
   ∫ ω, ∑ a, ∑ x, F a x ω ∂allMeasure (T3 L) (T3 L) = ∑ a, ∑ x, ∫ ω, F a x ω ∂allMeasure (T3 L) (T3 L) := by
  intro F h
  have h' := fun a => integrable_finsetSum Finset.univ fun x _ => h a x
  refine ⟨integrable_finsetSum _ fun a _ => h' a, ?_⟩
  rw [integral_finsetSum _ fun a _ => h' a]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun x _ => h a x
 obtain ⟨hF, f1⟩ := hsum (hhP1 l v Y g) fun a x => (key a x).1
 obtain ⟨hQ, f2⟩ := hsum (hhQ l v Y g) fun a x => (key a x).2.1
 obtain ⟨hG, -⟩ := hsum (hhG b l v Y g) (hhG_int b l v Y g hg)
 obtain ⟨hDD, -⟩ := hsum (hhD b l v Y g) (hhD_int b l v Y g hg)
 obtain ⟨hD, hDe⟩ := hh_dip b l v Y g hg
 refine ⟨hF, hD, hG, ?_⟩
 have hR : (∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
   ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
    ∫ ω, ∑ a, ∑ x, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
  refine Eq.trans ?_ (congrArg₂ (· + ·) f1 f2).symm
  beta_reduce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (key a x).2.2
 rw [hR]
 refine hh_arith hδ hδ1 (integral_nonneg fun ω => Finset.sum_nonneg fun a _ =>
  Finset.sum_nonneg fun x _ => hhQ_nonneg l v Y g a x ω)
  (D := ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L)) ?_ ?_
 ·rw [hDe, ← integral_const_mul, ← integral_const_mul, ← integral_add hQ (hDD.const_mul kap0)]
  exact integral_mono (hG.const_mul alpha3) (hQ.add (hDD.const_mul kap0)) fun ω => hh_all b l v Y g hb ω
 ·exact (integral_sub hF (hD.const_mul ((1 - δ) * kap0))).trans (congrArg _ (integral_const_mul _ _))

end WeakExchange.Flex
