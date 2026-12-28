-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexPrice
public import WeakExchange.FlexSchedule
public import WeakExchange.FlexWeak
public import WeakExchange.FlexMarks
public import WeakExchange.TextureTest
import all WeakExchange.TextureTest
import all WeakExchange.TextureWalls
import Mathlib

/-! # The fixed-translation estimate for the complete family of rectangular partitions -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate
open Filter Topology HubbardCoexistence.Phys.Plaquette
open WeakExchange.Texture WeakExchange.FixedWeak

theorem enlarged_wall [Mesh] {L l : ℕ} [NeZero L] (hl : 5 ≤ l) (hL : 16*l ≤ L)
    {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1/8) (hκC : κ ≤ 1/(16*weakConst))
    (hlC : weakConst ≤ l) (hlκ : 4/κ ≤ l) (hCl : 4*weakConst/κ ≤ l)
    (v : T3 L) (G : Sections L) (hg : ∀ Y, IsHoleFamily Y (G Y)) :
    Flex.sumW (2*κ) l v G ≤ κ*l*Texture.kinetic G + mass G/(l:ℝ)^5 := by
  refine (sumW_le_of_holeFamily hl hL (by positivity : 0 < 2*κ)
    (by linarith only [hk]) v G hg).trans ?_
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  refine le_trans ?_ (Texture.arithmetic hl1 weakConst_pos (Texture.kinetic_nonneg G) (mass_nonneg G)
    hκ hκC hlC hlκ hCl)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) le_rfl
  unfold Texture.kinetic
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact walk_sqn_nonneg _
  · exact le_rfl

def PotentialTest [Mesh] (L l b : ℕ) [NeZero L] (R κ δ r lip : ℝ) : Prop :=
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
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh], IsEvenTorusSize L → q ∣ L →
        let l := Exterior.side R
        PotentialTest L l b R κ δ (loopLen 3 (2*l)) ((1800+4)/q)

/-- The two smallness requirements for κ are imposed together after
choosing the boundary weight. Both estimates hold for every translation. -/
theorem localTests_of_potential (h : PotentialEstimate) : LocalTests := by
  obtain ⟨δ₀,h₀,h⟩ := h
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ hδ₀ b hb Cw hw
  obtain ⟨κ₀,hκ₀,hv⟩ := h δ hδ hδ₀ b hb
  obtain ⟨hw₀,hw₁⟩ := Flex.first_test_side_eventually δ Cw hδ hw
  refine ⟨_,lt_min hκ₀ hw₀,?_⟩
  intro κ hκ hκ' C₂ hC₂
  obtain ⟨hv',hw'⟩ := le_min_iff.mp hκ'
  filter_upwards [hv κ hκ hv',hw₁ κ hκ hw',Marks.marked_eventually b hκ hC₂ hδ] with R hV hW hM
  intro q hq
  filter_upwards [hV q hq,hW q hq,hM q hq] with L hVL hWL hML
  intro _ _ hE hd l v ϕ hϕ A hs hlip g
  exact ⟨hWL v ϕ hϕ A hs hlip g,hML v ϕ hϕ A hs hlip g,hVL hE hd v ϕ hϕ A hs hlip g⟩

/-- The enlarged weak-wall allowance absorbs the full fixed-shift bound.
The remaining mass coefficient vanishes since the fifth power of the cell
length grows faster than the square of the polaron length. -/
theorem potential : PotentialEstimate := by
  obtain ⟨C,hC,hprice⟩ := family_prop_A_2
  refine ⟨1/2,by norm_num,?_⟩
  intro δ hδ hδ1 b hb
  have hd : δ/C < 1/C := div_lt_div_of_pos_right (by linarith) hC
  obtain ⟨κ₀,hκ₀,H⟩ := hprice (δ/C) (by positivity) hd b hb
  have hw := weakConst_pos
  refine ⟨min κ₀ (min (1/8) (1/(16*weakConst))),by positivity,?_⟩
  intro κ hκ hκ'
  obtain ⟨hκ1,hκ2⟩ := le_min_iff.mp hκ'
  obtain ⟨hκ3,hκ4⟩ := le_min_iff.mp hκ2
  obtain ⟨l₀,D,_,H⟩ := H κ hκ hκ1
  have grows (t : ℝ) : ∀ᶠ R : ℝ in atTop, t ≤ Exterior.root R :=
    Exterior.root_grows.eventually (eventually_ge_atTop t)
  filter_upwards [eventually_ge_atTop (0:ℝ),grows 5,grows l₀,grows weakConst,
    grows (4/κ),grows (4*weakConst/κ),grows (D/δ)] with R hR ht5 htl htC htk htck htd
  let l := Exterior.side R
  have ht : 1 ≤ Exterior.root R := by linarith only [ht5]
  have htl' : Exterior.root R ≤ (l:ℝ) :=
    (show Exterior.root R ≤ Exterior.root R ^ 9 by
      simpa using Exterior.power_drop ht (by decide : 1 ≤ 9)).trans (Exterior.ceil_bounds ht 9).1
  have hl : 5 ≤ l := by exact_mod_cast ht5.trans htl'
  have hl₀ : l₀ ≤ l := by exact_mod_cast htl.trans htl'
  have hs := Texture.scale hδ hR ht htd
  intro q _
  obtain ⟨N,hN⟩ := exists_nat_gt (C*l)
  filter_upwards [eventually_ge_atTop (16*l),eventually_ge_atTop N] with L hL hn
  intro _ _ _ _ l' v ϕ hϕ A hsupp _ g
  let F := family g ϕ
  have hF : ∀ Y, IsHoleFamily Y (F Y) := family_valid g ϕ
  have hbnd := enlarged_wall hl hL hκ hκ3 hκ4 (htC.trans htl') (htk.trans htl')
    (htck.trans htl') v F hF
  have hv : sumV κ l v F ≤ (1+C*(δ/C))*sumG b l v F + C*(δ/C)*Texture.kinetic F +
      D/(l:ℝ)^5*mass F :=
    H L l v F hl₀ (hN.le.trans (Nat.cast_le.mpr hn)) hF hbnd
  rw [mul_div_cancel₀ _ hC.ne'] at hv
  have hr : 0 ≤ (loopLen 3 (2*l):ℝ) := Nat.cast_nonneg _
  have ho : mass F ≤ occupation .d3 (thicken .d3 (loopLen 3 (2*l)) A) g := by
    refine (show mass F = weightedOccupation ϕ g from family_hole_sum g ϕ).le.trans ?_
    exact weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) _
      (fun x hx => Crude.self_subset_thicken hr A (hsupp x hx)) g
  have hk : weightedKinetic .d3 R ϕ g = R^2*Texture.kinetic F := kinetic_sum (by omega) R g ϕ
  have hwall := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hh := Texture.price_arith hv (Texture.kinetic_nonneg F) (mass_nonneg F) ho hwall hδ hs
  rw [← hk] at hh
  exact hh

theorem local_tests : LocalTests := localTests_of_potential potential

theorem fixed_at_ratio : Flex.FixedAtRatio alpha0 :=
  at_ratio finite_at_alpha0 local_tests

end WeakExchange.Flex
