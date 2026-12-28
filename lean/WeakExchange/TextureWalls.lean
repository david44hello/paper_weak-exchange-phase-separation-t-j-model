-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TextureLoops
import Mathlib

/-! # Bound for the enlarged weak walls at every shift -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

open FixedWeak

private lemma arithmetic {l C κ k h : ℝ} (hl : 1 ≤ l) (hC : 0 < C) (hk : 0 ≤ k)
    (hh : 0 ≤ h) (hκ : 0 < κ) (hκC : κ ≤ 1/(16*C)) (hlC : C ≤ l)
    (hlκ : 4/κ ≤ l) (hCl : 4*C/κ ≤ l) :
    2*k + C * (((2*κ)^2 + 1/l^3) * l * k + 1/l^6 * h) ≤ κ*l*k + h/l^5 := by
  have hl0 := zero_lt_one.trans_le hl
  have hk1 := (le_div_iff₀ (by positivity : 0 < 16*C)).mp hκC
  have hk2 := (div_le_iff₀ hκ).mp hlκ
  have hk3 := (div_le_iff₀ hκ).mp hCl
  have ha : C*(2*κ)^2 ≤ κ/4 := by nlinarith only [mul_le_mul_of_nonneg_right hk1 hκ.le]
  have hb : C*(1/l^3) ≤ κ/4 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < l^3)]
    have hl3 : l ≤ l^3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
    linarith only [hk3,mul_le_mul_of_nonneg_left hl3 hκ.le]
  have hc : 2 + C*((2*κ)^2 + 1/l^3)*l ≤ κ*l := by
    rw [mul_add]
    linarith only [hk2,mul_le_mul_of_nonneg_right (add_le_add ha hb) hl0.le]
  have hd : C * (1/l^6) ≤ 1/l^5 := by
    refine (mul_le_mul_of_nonneg_right hlC (by positivity : 0 ≤ 1/l^6)).trans_eq ?_
    field_simp
  rw [show h/l^5 = 1/l^5*h by ring]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_right hc hk)
    (mul_le_mul_of_nonneg_right hd hh))
  ring

theorem enlarged_wall {L l : ℕ} [NeZero L] (hl : 5 ≤ l) (hL : 16*l ≤ L)
    {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1/8) (hκC : κ ≤ 1/(16*weakConst))
    (hlC : weakConst ≤ l) (hlκ : 4/κ ≤ l) (hCl : 4*weakConst/κ ≤ l)
    (v : T3 L) (G : Sections L) (hg : ∀ Y, IsHoleFamily Y (G Y)) :
    FixedShift.sumW (2*κ) l v G ≤ κ*l*kinetic G + mass G/(l:ℝ)^5 := by
  refine (sumW_le_of_holeFamily hl hL (by positivity : 0 < 2*κ)
    (by linarith only [hk]) v G hg).trans ?_
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  refine le_trans ?_ (arithmetic hl1 weakConst_pos (kinetic_nonneg G) (mass_nonneg G)
    hκ hκC hlC hlκ hCl)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) le_rfl
  unfold kinetic
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact walk_sqn_nonneg _
  · exact le_rfl

end WeakExchange.Texture
