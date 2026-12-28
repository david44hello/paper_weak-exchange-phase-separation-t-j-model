-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LargeCubes
import WeakExchange.FlexConclusion
import WeakExchange.SpatialLeaf
public import WeakExchange.JointLeaf
import WeakExchange.Absorb
import WeakExchange.FlexResult
import Mathlib

/-! # A lower bound on the testing scale chosen after fixing the exchange

The block widths tend to infinity and the charge for an intermediate
block tends to zero. Choose one level satisfying both requirements.
Increasing the deficit only shrinks the interval and the class of states.
-/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

section
variable {d : Dim} {J b c m : ℝ} {q M : ℕ}

/-- At a fixed exchange the chain yields both pressure zero and the
test cube. The relative enlargement is chosen before the last read. -/
theorem large_spatial_of_leaf_bound (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J))
    (hb : 0 < b) (hb' : b < 1/8) (hq : 0 < q) (hm : 1 ≤ M)
    (hc : smallCharges d b c (width d J q) M)
    (hp : 0 < readPayment d J c q)
    (hx : cutoff d J (8*b) ∈ Set.Ioo (0:ℝ) 1)
    (hs : Supports (energy d J) (cutoff d J (8*b)) m)
    (hl : LeafBound d J (8*b) m (readPayment d J c q) q M) :
    AffineAt d J (8*b) ∧ LargeSpatialAt d J (8*b) := by
  have hz := pressure_of_leaf_bound hJ hR hb hb' hq hm hc hp hx hs hl
  have hconv := (thermodynamic d hJ).2.1
  refine ⟨affine_of_pressure hconv hx hs hz, ?_⟩
  intro ε hε B
  obtain ⟨r,hr⟩ := choose_test_ratio d hb
  have hw : ∀ᶠ k : ℕ in atTop, B < width d J (blockSide q (k+r)) :=
    ((width_top d hJ hq).comp (tendsto_add_atTop_nat r)).eventually (eventually_gt_atTop B)
  obtain ⟨k,hk,hB⟩ := (((price_error_limit d J b c ε q r).eventually
    (gt_mem_nhds hε)).and hw).exists
  let N := blockSide q (k+r)
  let A := countPrice d J b ε q k r / readPayment d J c q
  have hA : 0 < A := div_pos (countPrice_pos d hJ hb hε hq k r) hp
  have hsmall : A * readError d J b q k < ε := hk
  obtain ⟨η,hη,hη'⟩ : ∃ η : ℝ, 0 < η ∧ A * (readError d J b q k + η) < ε := by
    refine ⟨(ε - A * readError d J b q k) / A / 2,
      half_pos (div_pos (sub_pos.mpr hsmall) hA),?_⟩
    rw [mul_add, ← mul_div_assoc, mul_div_cancel₀ _ hA.ne']
    linarith
  have hN : 0 < N := blockSide_pos hq _
  have htrial : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → N ∣ L →
      ∀ h ≤ torusSites d L, ∀ f : Wave d L, sector d L h f → nsq f = 1 →
        waveCount d J b ε N f ≤ A * (torusGrand d L J m h f +
          (readError d J b q k + η) * torusSites d L) := by
    filter_upwards [hl η hη, eventually_ge_atTop (2*q)] with L hleaf hL
    intro _ he hd h hh f hf h1
    have hd' : q ∣ L := (dvd_blockSide q (k+r)).trans hd
    exact wave_count_bound hd' hL hd hJ hR hb hb'.le hc hm (hr q k) hε hz hp hf h1
      (fun D u g => hleaf he D h hh u g)
  have hmean := Pad.transport hN hJ ⟨hx.1.le,hx.2.le⟩
    (straight_of_zero hconv hx hs hz) hA.le hη' htrial
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hmean
  have hR' := zero_lt_one.trans_le hR
  refine ⟨width d J N,N,max L₀ N,hB,div_pos (by positivity) hR',hN,
    div_mul_cancel₀ _ hR'.ne',le_max_right _ _,?_⟩
  intro L _ hL hbig h hh hx' ρ hρ O ho
  exact translate_of_mean _ _ _ _ _ _ _ ho
    (hL₀ L ((le_max_left _ _).trans hbig) hL h hh hx' ρ hρ)

end

theorem large_weaken_deficit (d : Dim) {J ν ν' : ℝ} (hj : 0 < J)
    (_hp : 0 < ν) (hle : ν ≤ ν') (hl : ν' < 1)
    (ha : AffineAt d J ν) (hs : LargeSpatialAt d J ν) :
    AffineAt d J ν' ∧ LargeSpatialAt d J ν' := by
  have hρ := Sec1.rhoStarConst_pos d
  have hc : cutoff d J ν' ≤ cutoff d J ν := by
    unfold cutoff
    gcongr
  have hc' : 0 ≤ cutoff d J ν' := by
    have := sub_pos.mpr hl
    unfold cutoff; positivity
  refine ⟨⟨ha.1, ⟨hc', hc.trans ha.2.1.2⟩,
    fun y hy => ha.2.2 y ⟨hy.1, hy.2.trans hc⟩⟩, ?_⟩
  intro ε hε B
  obtain ⟨ℓ, q, N, hB, hlp, hq, he, hN, h⟩ := hs ε hε B
  refine ⟨ℓ, q, N, hB, hlp, hq, he, hN, ?_⟩
  intro L _ hL hbig k hk hcut ρ hρg O hO
  obtain ⟨z, hz⟩ := h L hL hbig k hk
    (hcut.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))) ρ hρg O hO
  refine ⟨z, le_trans ?_ hz⟩
  unfold middleFraction
  dsimp only
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun X _ => ?_) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Sec7.holeSetProb_nonneg_of_pos hρg.1 X)
  have hν : (1 - ν') * (rhoStarConst d * ℓ ^ d.toNat) ≤
      (1 - ν) * (rhoStarConst d * ℓ ^ d.toNat) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  split_ifs <;> norm_num
  grind

theorem large_joint_of_small_deficits (d : Dim) {ν₀ : ℝ} (hn : 0 < ν₀)
    (h : ∀ ν : ℝ, 0 < ν → ν < 1 → ν ≤ ν₀ → ∃ Jν : ℝ, 0 < Jν ∧
      ∀ J : ℝ, 0 < J → J ≤ Jν → HasEnergyLimit d J ∧ AffineAt d J ν ∧ LargeSpatialAt d J ν) :
    LargeJointLaw d := by
  intro ν hp hl
  let ν' := min ν ν₀
  have hpos := lt_min hp hn
  obtain ⟨c, hc, ht⟩ := h ν' hpos ((min_le_left _ _).trans_lt hl) (min_le_right _ _)
  refine ⟨c, hc, fun J hj hJ => ?_⟩
  obtain ⟨he, ha, hs⟩ := ht J hj hJ
  exact ⟨he, large_weaken_deficit d hj hpos (min_le_left _ _) hl ha hs⟩


/-- Both the energy and the spatial conclusion use one choice of the
small exchange threshold, independent of the accuracy of the spatial test. -/
theorem large_joint_of_leaf (d : Dim) (hl : LeafLaw d) : LargeJointLaw d := by
  obtain ⟨b₀,c,hb₀,hmax,hc,hf⟩ := hl
  apply large_joint_of_small_deficits d (show 0 < 8*b₀ by positivity)
  intro ν hp hu hn
  let b := ν/8
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ b₀ := by unfold b; linarith
  have heq : ν = 8*b := by unfold b; ring
  have hsmall := hb'.trans_lt hmax
  obtain ⟨M,s₀,δ,hM,hs,hd,hd',hleaf⟩ := hf b hb hb'
  have hg : 0 < halfGain d b c := by unfold halfGain; positivity
  obtain ⟨s₁,_,hcost⟩ := smallCharges_threshold d b hb M hg
  let S := max s₀ s₁
  have hsl : s₀ ≤ S := le_max_left _ _
  have hsr : s₁ ≤ S := le_max_right _ _
  obtain ⟨R₀,hR₀,hfloor⟩ := hleaf (S+1) (by linarith)
  have he : ∀ᶠ J : ℝ in 𝓝[>] 0, max R₀ (1/δ) ≤ polaronR d (4/J) :=
    (large_length d).eventually_ge_atTop _
  obtain ⟨τ,hτ,ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min τ 1,lt_min hτ zero_lt_one,?_⟩
  intro J hj hj'
  have hJ := hj'.trans (min_le_right _ _)
  have hR := ht (show J ∈ Set.Ioc 0 τ from ⟨hj,hj'.trans (min_le_left _ _)⟩)
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hbig : 1 ≤ δ * polaronR d (4/J) := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hR
  obtain ⟨q,hq,hperiod,hqS⟩ := choose_period hr hd' hbig (hs.trans hsl)
  have hx := cutoff_interior d hj hJ hp hu
  have hthermo := thermodynamic d hj
  obtain ⟨m,hm⟩ := support_exists hthermo.2.1 hx
  have hbound : R₀ ≤ polaronR d (4/J) := (le_max_left _ _).trans hR
  rw [heq] at hx hm ⊢
  have hfloor' := hfloor J hj hbound q hq hperiod ⟨hsl.trans hqS.1,hqS.2⟩ m hm
  have hpay := gain_pos d hj hb hc hq
  rw [← readPayment_halfGain] at hfloor' hpay
  exact ⟨hthermo.1,large_spatial_of_leaf_bound hj (hR₀.trans hbound) hb hsmall hq
    (by omega : 1 ≤ M) (hcost _ (hsr.trans hqS.1)) hpay hx hm hfloor'⟩


namespace Flex
open CellSurface Absorb Exterior

/-- Use the same measured estimates as the joint theorem. -/
theorem large_cubes : LargeJointLaw .d3 := by
  obtain ⟨T,hT⟩ := schedule_of_ratio fixed_at_ratio
  obtain ⟨P⟩ := package_of_budget (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    hT (common_budget SmoothCollar.common_readings) (TruncatedPair.grid_replacement _)
  exact large_joint_of_leaf .d3 (leafLaw_of_section45 P)

end Flex
end WeakExchange
