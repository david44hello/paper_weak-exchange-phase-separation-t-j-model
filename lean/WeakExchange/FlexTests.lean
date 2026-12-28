-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexFixed
public import WeakExchange.FlexAverage
public import WeakExchange.FlexSums
public import WeakExchange.FixedTests
import all WeakExchange.FlexBracket
import Mathlib

/-! # Three finite tests on the same translated mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable [Mesh]

variable {L l : ℕ} [NeZero L]

theorem split {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    let G := family g ϕ
    ∫ ω, charge b l κ δ w β₁ v g ϕ ω ∂allMeasure (Sites .d3 L) (Sites .d3 L) =
      sumF l v G - (1-δ)*kap0*sumD b l v G + w*sumW κ l v G +
      β₁ * sumM b κ l v G + alpha3 * sumV κ l v G := by
  intro G
  have h := fun Y : Region .d3 L =>
    Flex.br_one b l hb hl hL v δ κ w β₁ Y (G Y) (family_valid g ϕ Y)
  unfold charge
  refine (integral_finsetSum Finset.univ fun Y _ => (h Y).1).trans ?_
  rw [Finset.sum_congr rfl fun Y _ => (h Y).2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

lemma inner_le (l : ℕ) (v : T3 L) (G : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) :
    sumKi l v G ≤ ∑ Y, ∑ a, ∑ x, sqn (hopVec (G Y) a x) := by
  unfold sumKi
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma absorb_grad {F D G W M V I a b c d e : ℝ}
    (h : F-a*b*D+a*c*G ≤ I) :
    F-a*b*D+d*W+e*M+c*V ≤ I + (d*W + e*M + c*(V-a*G)) := by
  linarith

set_option maxHeartbeats 500000 in
theorem charge_le {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (κ δ w β₁ R : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    R^2 * (∫ ω, charge b l κ δ w β₁ v g ϕ ω ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      weightedKinetic .d3 R ϕ g + R^2 * residual b l κ δ w β₁ v (family g ϕ) := by
  let G := family g ϕ
  have hi : sumF l v G - (1-δ)*kap0*sumD b l v G + (1-δ)*alpha3*sumG b l v G ≤ sumKi l v G :=
    Flex.br_hops b l hb hl hL v G (family_valid g ϕ) δ hδ hδ1
  have he := hi.trans (inner_le l v G)
  rw [kinetic_sum (by omega),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  have hs := split hb hl hL κ δ w β₁ v g ϕ
  dsimp only at hs
  rw [hs]
  unfold residual
  unfold G at he
  exact absorb_grad he

/-- The dipole subtraction controls the angular gradient for a cutoff-weighted
one-hole family as well. It needs neither a special translation nor any
symmetry in the positions of the other holes. -/
lemma gradient {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) (R : ℝ) :
    R^2 * (alpha3 * sumG b l v (family g ϕ)) ≤ 92 * weightedKinetic .d3 R ϕ g := by
  let G := family g ϕ
  let K := ∑ Y : Finset (T3 L), ∑ a, ∑ x, sqn (hopVec (G Y) a x)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hki : sumKi l v G ≤ K := inner_le l v G
  have hF : 0 ≤ sumF l v G := Flex.br_free_nonneg l v G
  have hD : sumD b l v G ≤ 48*sumF l v G :=
    Flex.br_dip b l hb hl hL v G (family_valid g ϕ)
  have hh (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
      sumF l v G - (1-δ)*kap0*sumD b l v G + (1-δ)*alpha3*sumG b l v G ≤ sumKi l v G :=
    Flex.br_hops b l hb hl hL v G (family_valid g ϕ) δ hd hd'
  have h0 := hh 0 le_rfl zero_le_one
  have h1 := hh 1 zero_le_one le_rfl
  simp only [sub_zero,one_mul] at h0
  simp only [sub_self,zero_mul,sub_zero,add_zero] at h1
  have he := Flex.br_grad_arith (by norm_num [kap0] : 0 ≤ kap0)
    (by norm_num [kap0]) hF hK hki h1 hD h0
  rw [kinetic_sum (by omega),mul_left_comm (92:ℝ)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

lemma three_terms {b : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L)
    {κ δ w β₁ R B : ℝ} (hd : 0 ≤ δ)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hK : weightedKinetic .d3 R ϕ g ≤ B)
    (hW : R^2*w*sumW κ l v (family g ϕ) ≤ δ*B)
    (hM : R^2*β₁*sumM b κ l v (family g ϕ) ≤ δ*B)
    (hV : R^2*alpha3*(sumV κ l v (family g ϕ) -
      (1+δ)*sumG b l v (family g ϕ)) ≤ δ*B) :
    R^2*residual b l κ δ w β₁ v (family g ϕ) ≤ 187*δ*B := by
  have hg := mul_le_mul_of_nonneg_left ((gradient hb hl hL v g ϕ R).trans
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 92))) hd
  unfold residual
  linarith only [hg,hW,hM,hV]

def tests (L l b : ℕ) [NeZero L] (R κ δ w β₁ r lip : ℝ) :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) →
    ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
      (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
    let G := family g ϕ
    let B := weightedKinetic .d3 R ϕ g + (l:ℝ) * weightedWallKinetic .d3 l v R ϕ g +
      occupation .d3 (thicken .d3 r A) g
    R^2*w*sumW κ l v G ≤ δ*B ∧
    R^2*β₁*sumM b κ l v G ≤ δ*B ∧
    R^2*alpha3*(sumV κ l v G - (1+δ)*sumG b l v G) ≤ δ*B

private lemma combine {K O P W A B C δ t : ℝ}
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hP : 0 ≤ P) (hPO : P ≤ O)
    (hc : 1 ≤ C) (hd : 0 < δ) (hcd : C*δ ≤ 1) (ht : t^2 ≤ 1)
    (h : A ≤ (1+C*δ)*B + C*δ*t^2*P)
    (hb : B ≤ K + 187*δ * (K + W + O)) :
    A ≤ (1+375*C*δ)*K + 375*C*δ*W + 375*C*δ*O := by
  have h0 : 0 ≤ O := hP.trans hPO
  have hc0 : 0 < C := by linarith
  have h1 : C*δ*t^2*P ≤ C*δ*O :=
    mul_le_mul (mul_le_of_le_one_right (by positivity) ht) hPO hP (by positivity)
  have h2 : (1+C*δ) * δ ≤ 2*C*δ :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ K+W+O by positivity)
  have h4 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+C*δ)
  linarith only [h,h1,h3,h4,show 0 ≤ C*δ*W by positivity]

theorem fixed_of_tests {W : Window} (hα : W.α = alpha0)
    {b : ℕ} {κ δ w β₁ R C ε r lip : ℝ}
    (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8*b+4 ≤ L) (hr : 0 ≤ r)
    (hc : 1 ≤ C) (hδ : 0 < δ) (hcd : C*δ ≤ 1) (he : (R*ε)^2 ≤ 1)
    (hbody : Bound C δ κ w β₁ ε b l L W)
    (hres : tests L l b R κ δ w β₁ r lip) :
    SpinLabelOneBodyFixedShift L l W R δ (375*C) r lip := by
  intro v ϕ hϕ A hs hlip g
  have h1 := averaged_bound v g ϕ hϕ hα R hb hl hL hbody
  have hδ1 : δ ≤ 1 := by nlinarith
  have h2 := charge_le hb hl hL κ δ w β₁ R hδ.le hδ1 v g ϕ
  obtain ⟨hW,hM,hV⟩ := hres v ϕ hϕ A hs hlip g
  have hφ (x) : |ϕ x| ≤ 1 := by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2
  have ho := weightedOccupation_le_occupation_of_supp ϕ hφ (thicken .d3 r A)
    (fun x hx => Crude.self_subset_thicken hr A (hs x hx)) g
  have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have ha := le_add_of_le_of_nonneg (le_add_of_nonneg_right (a := weightedKinetic .d3 R ϕ g) hw)
    ((weightedOccupation_nonneg ϕ g).trans ho)
  have h3 := three_terms hb hl hL hδ.le v g ϕ ha hW hM hV
  rw [mul_assoc (375*C*δ) (l:ℝ)]
  exact combine (weightedKinetic_nonneg R ϕ g) hw (weightedOccupation_nonneg ϕ g)
    ho hc hδ hcd he h1 (h2.trans (add_le_add le_rfl h3))

omit [Mesh] in
/-- Every finite comparison can now be checked against the explicit scale
conditions of the signed theorem and the three spatial error estimates.
Their simultaneous feasibility on the slow scale is not asserted. -/
theorem finite_comparison :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ [Mesh] (R ε w β₁ r lip : ℝ) (W : Window) (l L : ℕ) [NeZero L], W.n = n → W.α = alpha0 →
      0 < ε → ε ≤ ε₀ → (R*ε)^2 ≤ 1 → 1 / (W.s : ℝ)^2 ≤ A * ε^2 →
      2^(n+2)*W.s ≤ L → 8*b+4 ≤ L → 1 ≤ l → C₂ ≤ l → C₂*l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w*l → C₂*ε*l ≤ 1 → C₂*ε ≤ β₁ → 0 ≤ r →
      tests L l b R κ δ w β₁ r lip →
      SpinLabelOneBodyFixedShift L l W R δ (375*C) r lip := by
  obtain ⟨C,hC,hh⟩ := available
  refine ⟨C,hC,?_⟩
  intro δ hd hd'
  obtain ⟨n,hn,hh⟩ := hh δ hd hd'
  refine ⟨n,hn,?_⟩
  intro A hA
  obtain ⟨b,Cw,hb,hCw,κ₀,hκ₀,hh⟩ := hh A hA
  refine ⟨b,Cw,hb,hCw,κ₀,hκ₀,?_⟩
  intro κ hk hk'
  obtain ⟨ε₀,C₂,hε₀,hC₂,h⟩ := hh κ hk hk'
  refine ⟨ε₀,C₂,hε₀,hC₂,?_⟩
  intro _ R ε w β₁ r lip W l L _ hn' hα he he' hRe hs hL hL' hl' hl hlL hw hw' hwl hel heβ hr ht
  have hcd : C*δ ≤ 1 := ((lt_div_iff₀' (by linarith : 0 < C)).mp hd').le
  exact fixed_of_tests hα hb hl' hL' hr hC hd hcd hRe
    (h ε w β₁ W l L hn' he he' hs hL hl hlL hw hw' hwl hel heβ) ht

end WeakExchange.Flex
