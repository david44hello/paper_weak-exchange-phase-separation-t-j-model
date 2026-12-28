-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexTests
public import WeakExchange.FixedSchedule
import Mathlib

/-! # One common window schedule for every mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate
open Filter Topology HubbardCoexistence.Phys.Plaquette

def fixed [Mesh] (L q l : ℕ) [NeZero L] (W : Window) (R δ' CII : ℝ) :=
  Flex.SpinLabelOneBodyFixedShift L l W R δ' CII
    (loopLen 3 (2*l) : ℝ) ((1800+4)/(q:ℝ))

def onWindow (α CII δ : ℝ) (n : ℕ) (R : ℝ) (s : ℕ) :=
  ∀ W : Window, W.n = n → W.s = s → W.α = α → W.δ = 1/16 →
    ∀ q : ℕ, R ≤ (q:ℝ) → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh],
      IsEvenTorusSize L → q ∣ L → fixed L q (Exterior.side R) W R δ CII

/-- The constant and block count are independent of B. All later choices,
including the threshold for R, may depend on the bound B on R/s. -/
def FixedAtRatio (α : ℝ) : Prop :=
  ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ B : ℝ, 1 ≤ B → ∀ᶠ R : ℝ in atTop, ∀ s : ℕ, R ≤ B * s →
        onWindow α CII δ n R s

def ScheduledEstimate (α : ℝ) (T : Balanced.ScaleTest) : Prop :=
  ∃ CII : ℝ, 0 ≤ CII ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      ∀ s : ℝ → ℕ, T.passes n s → Balanced.SlowScale n s → Tendsto s atTop atTop →
        Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) →
        (∀ R, ∃ j : ℕ, s R = 2^j) →
        ∀ᶠ R : ℝ in atTop, onWindow α CII δ n R (s R)

theorem schedule_of_ratio {α : ℝ} (h : FixedAtRatio α) :
    ∃ T : Balanced.ScaleTest, ScheduledEstimate α T := by
  obtain ⟨C,hC,h⟩ := h
  choose δ hd hde n hn hwin using
    (fun k : ℕ => h (1 / ((k:ℝ)+1)) (by positivity))
  let T : Balanced.ScaleTest :=
    { holds := fun m k R s => m = n k → onWindow α C (δ k) (n k) R s
      uniform := by
        intro m k _ B hb
        filter_upwards [hwin k B hb] with R hr
        exact fun s hs _ => hr s hs }
  refine ⟨T,C,hC,?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hε : 1 / ((k:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ he).mp (by linarith)
  refine ⟨δ k,hd k,(hde k).trans hε,n k,hn k,?_⟩
  intro s hp _ _ _ _
  filter_upwards [hp k] with R hr
  exact hr rfl

/-- Uniform dependence on the number of blocks and the ratio parameter.
The auxiliary constants may depend on the ratio. -/
def FiniteEstimate (α : ℝ) : Prop :=
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ [Mesh] (R ε w β₁ r lip : ℝ) (W : Window) (l L : ℕ) [NeZero L], W.n = n → W.α = α →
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
      ∀ q : ℕ, R ≤ q → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh], IsEvenTorusSize L → q ∣ L →
        let l := Exterior.side R
        tests L l b R κ δ (Cw/l) (C₂/R) (loopLen 3 (2*l)) ((1800+4)/q)

/-- The threshold in R is chosen after B, so the finite comparison is only
used where the full set of inequalities on its auxiliary parameters holds. -/
theorem at_ratio {α : ℝ} (hf : FiniteEstimate α) (ht : LocalTests) :
    Flex.FixedAtRatio α := by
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
  intro _ _ hEven hdiv
  exact hf R (1/R) (Cw/l) (H/R) (loopLen 3 (2*l)) ((1800+4)/q) W l L
    hW hα he0 he1 hre ha hL hLb hl hHl (hN.le.trans (Nat.cast_le.mpr hLN))
    hw0 hw1 hw2 hel hβ (Nat.cast_nonneg _) (htest hEven hdiv)

end WeakExchange.Flex
