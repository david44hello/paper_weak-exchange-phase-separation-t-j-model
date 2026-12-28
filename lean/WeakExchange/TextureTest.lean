-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TexturePrice
public import WeakExchange.TextureWalls
public import WeakExchange.FixedTwo
import Mathlib

/-! # The potential test at the physical cell length -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

open Filter FixedShift Outside FixedWeak
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette

private lemma scale {δ D R : ℝ} (hd : 0 < δ) (hR : 0 ≤ R)
    (ht : 1 ≤ Exterior.root R) (hdt : D/δ ≤ Exterior.root R) :
    R^2*(D/(Exterior.side R:ℝ)^5) ≤ δ := by
  let t := Exterior.root R
  have hl : t^9 ≤ (Exterior.side R:ℝ) := (Exterior.ceil_bounds ht 9).1
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl0 := lt_of_lt_of_le (by positivity : 0 < t^9) hl
  have hd' : D ≤ t*δ := (div_le_iff₀ hd).mp hdt
  have hi : R^2*t ≤ (Exterior.side R:ℝ)^5 := by
    calc R^2*t = (t^20)^2*t := by rw [show t^20 = R from Exterior.root_pow hR]
         _ = t^41 := by ring
         _ ≤ t^45 := Exterior.power_drop ht (by decide)
         _ = (t^9)^5 := by ring
         _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 5
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (Exterior.side R:ℝ)^5)]
  exact (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)).trans
    (by rw [← mul_assoc,mul_comm _ δ]; exact mul_le_mul_of_nonneg_left hi hd.le)

private lemma price_arith {V G K P W O R δ D : ℝ} (hV : V ≤ (1+δ)*G + δ*K + D*P)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hO : P ≤ O) (hW : 0 ≤ W) (hd : 0 < δ)
    (hD : R^2*D ≤ δ) :
    R^2*alpha3*(V-(1+δ)*G) ≤ δ*(R^2*K+W+O) := by
  have ha : 0 ≤ alpha3 := by norm_num [alpha3]
  have hb : alpha3 ≤ 1 := by norm_num [alpha3]
  have h : R^2*(V-(1+δ)*G) ≤ δ*(R^2*K+W+O) := by
    linarith only [mul_le_mul_of_nonneg_left hV (sq_nonneg R),
      mul_le_mul_of_nonneg_right hD hP, mul_le_mul_of_nonneg_left hO hd.le,
      mul_nonneg hd.le hW]
  rw [mul_comm _ alpha3,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h ha).trans ?_
  have ho := hP.trans hO
  exact mul_le_of_le_one_left (by positivity) hb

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
  have hs := scale hδ hR ht htd
  intro q _
  obtain ⟨N,hN⟩ := exists_nat_gt (C*l)
  filter_upwards [eventually_ge_atTop (16*l),eventually_ge_atTop N] with L hL hn
  intro _ _ _ l' v ϕ hϕ A hsupp _ g
  let F := family g ϕ
  have hF : ∀ Y, IsHoleFamily Y (F Y) := family_valid g ϕ
  have hbnd := enlarged_wall hl hL hκ hκ3 hκ4 (htC.trans htl') (htk.trans htl')
    (htck.trans htl') v F hF
  have hv : sumV κ l v F ≤ (1+C*(δ/C))*sumG b l v F + C*(δ/C)*kinetic F +
      D/(l:ℝ)^5*mass F :=
    H L l v F hl₀ (hN.le.trans (Nat.cast_le.mpr hn)) hF hbnd
  rw [mul_div_cancel₀ _ hC.ne'] at hv
  have hr : 0 ≤ (loopLen 3 (2*l):ℝ) := Nat.cast_nonneg _
  have ho : mass F ≤ occupation .d3 (thicken .d3 (loopLen 3 (2*l)) A) g := by
    refine (show mass F = weightedOccupation ϕ g from family_hole_sum g ϕ).le.trans ?_
    exact weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) _
      (fun x hx => Crude.self_subset_thicken hr A (hsupp x hx)) g
  have hk : weightedKinetic .d3 R ϕ g = R^2*kinetic F := kinetic_sum (by omega) R g ϕ
  have hwall := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hh := price_arith hv (kinetic_nonneg F) (mass_nonneg F) ho hwall hδ hs
  rw [← hk] at hh
  exact hh

theorem local_tests : LocalTests := localTests_of_potential potential

theorem fixed_at_ratio : Exterior.FixedAtRatio alpha0 :=
  at_ratio finite_at_alpha0 local_tests

end WeakExchange.Texture

namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface

/-- The local weighted comparison and the complementary one-body
replacement are supplied for all three conclusions. -/
theorem three_dimensional_of_gluing (hg : Exterior.GluingEstimate) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_tests_and_gluing Texture.local_tests hg

end WeakExchange
