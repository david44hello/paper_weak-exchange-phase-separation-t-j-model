-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedParameters
import Mathlib

/-! # From the three finite spatial tests to the comparison on balanced windows -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedShift
open Outside HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open HubbardTexture (alpha0)
open Filter Topology

/-- Uniform dependence on the number of blocks and the ratio parameter.
The auxiliary constants may depend on the ratio. -/
def FiniteEstimate (α : ℝ) : Prop :=
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ (R ε w β₁ r lip : ℝ) (W : Window) (l L : ℕ) [NeZero L], W.n = n → W.α = α →
      0 < ε → ε ≤ ε₀ → (R*ε)^2 ≤ 1 → 1 / (W.s : ℝ)^2 ≤ A * ε^2 →
      2^(n+2)*W.s ≤ L → 8*b+4 ≤ L → 1 ≤ l → C₂ ≤ l → C₂*l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w*l → C₂*ε*l ≤ 1 → C₂*ε ≤ β₁ → 0 ≤ r →
      tests L l b R κ δ w β₁ r lip →
      SpinLabelOneBodyFixedShift L l W R δ (375*C) r lip

theorem finite_at_alpha0 : FiniteEstimate alpha0 := finite_comparison

/-- The three spatial tests at the physical side length. The smallness
threshold for κ may depend on the weight constant Cw. -/
def LocalTests : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ b : ℕ, 1 ≤ b → ∀ Cw : ℝ, 0 < Cw →
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
    ∀ C₂ : ℝ, 0 < C₂ → ∀ᶠ R : ℝ in atTop,
      ∀ q : ℕ, R ≤ q → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        let l := Exterior.side R
        tests L l b R κ δ (Cw/l) (C₂/R) (loopLen 3 (2*l)) ((1800+4)/q)

/-- The threshold in R is chosen after B, so the finite comparison is only
used where the full set of inequalities on its auxiliary parameters holds. -/
theorem at_ratio {α : ℝ} (hf : FiniteEstimate α) (ht : LocalTests) :
    Exterior.FixedAtRatio α := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨δ₀,h₀,ht⟩ := ht
  have hc := zero_lt_one.trans_le hC
  refine ⟨375*C, by positivity, ?_⟩
  intro ε he
  let δ := min (min ε δ₀) ((1/C)/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/C := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (by positivity))
  have he' : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h₀' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨n,hn,hf⟩ := hf δ hd hd'
  refine ⟨δ,hd,he',n,hn,?_⟩
  intro B hB
  obtain ⟨b,Cw,hb,hw,κ₀,hκ₀,hf⟩ := hf (B^2) (one_le_pow₀ hB)
  obtain ⟨κ₁,hκ₁,ht⟩ := ht δ hd h₀' b hb Cw hw
  let κ := min κ₀ κ₁
  have hk : 0 < κ := lt_min hκ₀ hκ₁
  obtain ⟨e,H,he,hH,hf⟩ := hf κ hk (min_le_left _ _)
  filter_upwards [parameters hw hH he,ht κ hk (min_le_right _ _) H hH] with R hp htR
  obtain ⟨hr,he0,he1,hre,hl,hHl,hw0,hw1,hw2,hel,hβ⟩ := hp
  intro s hs W hW hWs hα _ q hq
  let l := Exterior.side R
  have hs' : 0 < (W.s:ℝ) := by exact_mod_cast W.first
  have ha := window_parameter hr hs' (by rw [hWs]; exact hs : R ≤ B * W.s)
  obtain ⟨N,hN⟩ := exists_nat_gt (H*l)
  filter_upwards [htR q hq, eventually_ge_atTop (2^(n+2)*W.s),
    eventually_ge_atTop (8*b+4),eventually_ge_atTop N] with L htest hL hLb hLN
  intro _ hEven hdiv
  exact hf R (1/R) (Cw/l) (H/R) (loopLen 3 (2*l)) ((1800+4)/q) W l L
    hW hα he0 he1 hre ha hL hLb hl hHl (hN.le.trans (Nat.cast_le.mpr hLN))
    hw0 hw1 hw2 hel hβ (Nat.cast_nonneg _) (htest hEven hdiv)

end WeakExchange.FixedShift
