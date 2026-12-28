-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedTests
public import WeakExchange.ScaleSelection
import Mathlib

/-! # Choosing all auxiliary parameters for a bounded ratio R/s -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open HubbardTexture (alpha0)
open Filter Topology

/-- At fixed B choose A = B² in the finite comparison and ε = 1/R. -/
lemma window_parameter {B R : ℝ} {s : ℕ} (hR : 0 < R)
    (hs : 0 < (s : ℝ)) (hb : R ≤ B * s) :
    1 / (s:ℝ)^2 ≤ B^2 * (1/R)^2 := by
  rw [← one_pow 2,← div_pow,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ hs hR,one_mul]
  exact hb

/-- The choices w=Cw/l, β₁=C₂/R and ε=1/R meet the finite upper and
lower bounds once R is large. C₂ and Cw may be arbitrarily large. -/
theorem parameters {Cw C₂ ε₀ : ℝ} (hw : 0 < Cw) (hc : 0 < C₂) (he : 0 < ε₀) :
    ∀ᶠ R : ℝ in atTop, let l := Exterior.side R
      0 < R ∧ 0 < 1/R ∧ 1/R ≤ ε₀ ∧ (R*(1/R))^2 ≤ 1 ∧
      1 ≤ l ∧ C₂ ≤ l ∧ 0 < Cw/l ∧ Cw/l ≤ 1 ∧ Cw ≤ Cw/l*l ∧
      C₂*(1/R)*l ≤ 1 ∧ C₂*(1/R) ≤ C₂/R := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/ε₀),
    Exterior.root_grows.eventually_ge_atTop (max 1 (max Cw (2*C₂)))] with R hr hs ht
  let t := Exterior.root R
  let l := Exterior.side R
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hc' : 2*C₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hw' : Cw ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hb : t^9 ≤ (l:ℝ) ∧ (l:ℝ) ≤ 2*t^9 := Exterior.ceil_bounds ht1 9
  have htl : t ≤ (l:ℝ) := by
    apply le_trans _ hb.1
    simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  have hl : 1 ≤ l := by exact_mod_cast ht1.trans htl
  have hlp : 0 < (l:ℝ) := by exact_mod_cast hl
  have hR : t^20 = R := Exterior.root_pow hr.le
  refine ⟨hr,by positivity,?_,?_,hl,by linarith,by positivity,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ he).mp hs
  · rw [mul_one_div,div_self hr.ne',one_pow]
  · exact (div_le_one hlp).mpr (hw'.trans htl)
  · exact (div_mul_cancel₀ Cw hlp.ne').symm.le
  · rw [mul_one_div,div_mul_eq_mul_div,div_le_one hr]
    calc
      C₂ * (l:ℝ) ≤ C₂ * (2*t^9) := mul_le_mul_of_nonneg_left hb.2 hc.le
      _ = 2*C₂*t^9 := by ring
      _ ≤ t*t^9 := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = t^10 := by ring
      _ ≤ R := (Exterior.power_drop ht1 (by decide : 10 ≤ 20)).trans hR.le
  · rw [mul_one_div]

end WeakExchange.FixedShift
