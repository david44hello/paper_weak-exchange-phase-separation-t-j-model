-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GridPrice
public import WeakExchange.FixedWeak
public import WeakExchange.FixedMarks
public import WeakExchange.CloseMarked
import Mathlib

/-! # The weak bonds and marked sites at the same shift -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Outside HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open HubbardTexture (alpha3)
open Filter

namespace FixedShift

/-- The only remaining spatial test compares the potential of the spin
directions with the gradient of the flipped spins. -/
def PotentialTest (L l b : ℕ) [NeZero L] (R κ δ r lip : ℝ) : Prop :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) →
    ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
      (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
    let G := family g ϕ
    let B := weightedKinetic .d3 R ϕ g + (l:ℝ) * weightedWallKinetic .d3 l v R ϕ g +
      occupation .d3 (thicken .d3 r A) g
    R^2*alpha3*(sumV κ l v G - (1+δ)*sumG b l v G) ≤ δ*B

def PotentialEstimate : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ q : ℕ, R ≤ q →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        let l := Exterior.side R
        PotentialTest L l b R κ δ (loopLen 3 (2*l)) ((1800+4)/q)

theorem marked_eventually (b : ℕ) {κ C₂ δ : ℝ}
    (hκ : 0 < κ) (hC₂ : 0 < C₂) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ q : ℕ, R ≤ q →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        let l := Exterior.side R
        FixedMarks.MarkedTest L l b R κ δ (C₂/R) (loopLen 3 (2*l)) ((1800+4)/q) := by
  filter_upwards [FixedMarks.marked_test_side_of_closeHole
    CloseWeight.markedConst_pos.le CloseWeight.marked_close b hκ hC₂
    (show (0 : ℝ) ≤ 1800+4 by norm_num) hδ] with R hR
  intro q hq
  filter_upwards [hR q hq] with L hL
  intro _ l
  exact hL (FixedMarks.eight_mul_le_loopLen l) (by positivity) le_rfl

/-- The two smallness requirements for κ are imposed together after
choosing the boundary weight. Both estimates hold for every translation. -/
theorem localTests_of_potential (h : PotentialEstimate) : LocalTests := by
  obtain ⟨δ₀,h₀,h⟩ := h
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ hδ₀ b hb Cw hw
  obtain ⟨κ₀,hκ₀,hv⟩ := h δ hδ hδ₀ b hb
  obtain ⟨hw₀,hw₁⟩ := FixedWeak.first_test_side_eventually δ Cw hδ hw
  refine ⟨_,lt_min hκ₀ hw₀,?_⟩
  intro κ hκ hκ' C₂ hC₂
  obtain ⟨hv',hw'⟩ := le_min_iff.mp hκ'
  filter_upwards [hv κ hκ hv',hw₁ κ hκ hw',marked_eventually b hκ hC₂ hδ] with R hV hW hM
  intro q hq
  filter_upwards [hV q hq,hW q hq,hM q hq] with L hVL hWL hML
  intro _ hE hd l v ϕ hϕ A hs hlip g
  exact ⟨hWL v ϕ hϕ A hs hlip g,hML v ϕ hϕ A hs hlip g,hVL hE hd v ϕ hϕ A hs hlip g⟩

end FixedShift

theorem three_dimensional_of_potential_and_gluing (hv : FixedShift.PotentialEstimate)
    (hg : Exterior.GluingEstimate) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_tests_and_gluing (FixedShift.localTests_of_potential hv) hg

end WeakExchange
