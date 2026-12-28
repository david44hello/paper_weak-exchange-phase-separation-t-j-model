-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CloseWeight
import Mathlib

/-! # The close-hole term for marked sites at an arbitrary Lipschitz scale -/

@[expose] public section
noncomputable section
namespace WeakExchange.CloseWeight
open Outside HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def markedConst := 16 * max closeKinConst closeLipConst

lemma markedConst_pos : 0 < markedConst :=
  mul_pos (by norm_num) (lt_max_of_lt_left closeKinConst_pos)

theorem marked_close :
  ∀ {L : ℕ} [NeZero L] (l : ℕ), 1 ≤ l → 8 * l + 1 ≤ L →
    ∀ (A : Region .d3 L) {r R lip : ℝ},
      ((8 * l : ℕ) : ℝ) ≤ r → 0 < R → 0 ≤ lip →
      ∀ (ϕ : Sites .d3 L → ℝ),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
        ∀ (g : TJConf (Sites .d3 L) → ℂ),
          ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g ≤
            markedConst * (l : ℝ) ^ 2 *
              ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
                lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
  intro L _ l hl hL A r R lip hr hR _ ϕ hs hlip g
  rw [← closeSum_eq_weighted_closeHoleWt]
  push_cast at hr
  have h := closeSum_le_of_lip (m := 4*l) (by omega) (by omega) hR
    (by push_cast; linarith : 2*((4*l:ℕ):ℝ) ≤ r) ϕ A hs hlip g
  have hk := weightedKinetic_nonneg R ϕ g
  have ho := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
  let C := max closeKinConst closeLipConst
  refine h.trans ?_
  calc
    _ ≤ C * (((4*l:ℕ):ℝ)/R)^2 * weightedKinetic .d3 R ϕ g +
        C * (((4*l:ℕ):ℝ)*lip)^2 * occupation .d3 (thicken .d3 r A) g :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hk)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) ho)
    _ = _ := by unfold C markedConst; push_cast; ring

end WeakExchange.CloseWeight
