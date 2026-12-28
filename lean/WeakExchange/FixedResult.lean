-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorAssembly
public import WeakExchange.FixedSchedule
import Mathlib

/-! # The endpoint coefficient for the three-dimensional comparison -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardFerro.Excess HubbardSurface

/-- The boundary and turning estimate of Lemma 2.1 gives a positive
turning coefficient even when θ = thetaVal d. The term arising from
the difference of coefficients is needed only with its nonnegative sign. -/
theorem defect_and_turn (d : Dim) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
      ∀ (μ R θ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ R → θ ≤ thetaVal d → 1 ≤ s →
        η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
        kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ 2 * kappaConst d →
        balanced d R μ n s →
        ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
          IsAdmissibleGamma Ω χ Γ →
          c * integratedDefect d R μ n s Ω χ Γ +
            b * (R^2 * turnW d n s Ω χ Γ) ≤ latticeEnergy d R μ θ n s Ω χ Γ := by
  obtain ⟨c,hc,h⟩ := lemma_4_1 d
  obtain ⟨b,C,hb,_,h'⟩ := lemma_2_1_proved d
  refine ⟨c/2,b/2,half_pos hc,half_pos hb,?_⟩
  intro n hn
  obtain ⟨η₁,h₁,he₁⟩ := h n hn
  obtain ⟨η₂,h₂,he₂⟩ := h' n hn
  refine ⟨min η₁ η₂,lt_min h₁ h₂,?_⟩
  intro η hη hη'
  obtain ⟨μ₁,h₁,hm₁⟩ := he₁ η hη (le_min_iff.mp hη').1
  obtain ⟨μ₂,h₂,hm₂⟩ := he₂ η hη (le_min_iff.mp hη').2
  refine ⟨min μ₁ μ₂,lt_min h₁ h₂,?_⟩
  intro μ R θ s hμ hμ' hr hθ hs hl hu hk₁ hk₂ hbal Ω χ Γ hχ hΓ
  have hdef := hm₁ μ R θ s hμ (le_min_iff.mp hμ').1 hr hθ hs hl hu hk₁ hk₂ hbal Ω χ Γ hχ hΓ
  have hbase := (hm₂ μ s hμ (le_min_iff.mp hμ').2 hs hl hu Ω χ Γ hχ hΓ).1
  have hv := (excessX_eq_pos_neg_sub_turnW d n s hn hs μ Ω χ hχ Γ hΓ).2
  have hbdy := boundary_nonneg d hμ Ω χ
  have hw : b * turnW d n s Ω χ Γ ≤ excessX d n s μ Ω χ Γ :=
    (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hb.le
      (Real.rpow_nonneg hμ.le _)) hbdy)).trans hbase
  have ht : R^2 * (b * turnW d n s Ω χ Γ) ≤ latticeEnergy d R μ θ n s Ω χ Γ := by
    rw [balance_identity d R μ θ n s hbal]
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg R)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr hθ)) hv))
  linarith only [ht,hdef]

/-- The finite signed comparison at 0.653 and the balanced torus estimates
use exactly the same coefficient. The three spatial tests, gluing and
replacement remain explicit hypotheses. -/
theorem three_dimensional_of_local (ht : FixedShift.LocalTests)
    (hg : Exterior.GluingEstimate) (hr : Exterior.ReplacementEstimate HubbardTexture.alpha0) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  Exterior.three_dimensional_of_ratio (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    (FixedShift.at_ratio FixedShift.finite_at_alpha0 ht) hg hr

end WeakExchange
