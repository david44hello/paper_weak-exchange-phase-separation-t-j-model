-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.Outside for complete smooth readings on rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexExchangeFixed
public import WeakExchange.Outside
import all WeakExchange.Outside
import Mathlib

/-! # Proposition 4.6, Step 1 on a rectangular mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-- The exterior exchange inequality for complete smooth readings.
The dimension alone determines the constant. The numerical parameter
`N_read` is retained in the bound, while the reading itself uses only `τ₀`.
The mask is intersected with the low region after the reading. -/
theorem exterior_exchange_step1 (d : Dim) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (_D : Grid d L q)
        {τ₀ A : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 4 * l + 1 < L →
        0 < τ₀ → 0 ≤ A →
        ∀ (I : Region d L) (S₁ S_surf : Finset (Sites d L)),
        S₁ ⊆ nonVoidCubes d L q u →
        Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q) →
        S_surf ⊆ corners d L q →
        (∀ x ∈ rim d I ∪ rim d Iᶜ, siteCorner q x ∈ S_surf) →
        (∀ z ∈ S_surf, ∀ j, ((planes d I (cube q z) j).card : ℝ) ≤ A) →
        ∀ (f : Wave d L),
        labelMean d L l τ₀ (unifSiteLaw d L) (nonVoidZone d L q u) f
          (fun v s _ => exchangeDensity d.toNat *
            (((lowExchangeRegion d L l τ₀ v (nonVoidZone d L q u) s) ∩ Iᶜ).card : ℝ)) -
          C₁ * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) * nsq f -
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) * nsq f ≤
        exchangeDensity d.toNat * (Iᶜ.card : ℝ) * nsq f - singlets d Iᶜ f := by
  have hd_pos := Sec1.dim_toReal_pos d
  let C_nv : ℝ := 3 * d.toReal * (3 : ℝ) ^ d.toNat +
    3 * (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) +
    d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10)
  let C_sf : ℝ := 2 * (d.toNat : ℝ) +
    d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5)
  refine ⟨max C_nv C_sf, by positivity, ?_⟩
  intro _ L q l N_read _ _ D τ₀ A u hN hl h2lq hqL h4lL hτ₀ hA
    I S₁ S_surf hS₁ hcov hS_surf hrim hplanes f
  let E := Iᶜ
  let Y_zone := nonVoidZone d L q u
  have h2lL : 2 * l ≤ L := by omega
  -- Volume and boundary bounds on `E ∩ Y_zone` and `S₁.biUnion (enlarged d L q)`
  let U₁ : Region d L := S₁.biUnion (enlarged d L q)
  have hU₁_sub_Y : U₁ ⊆ Y_zone := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hS₁ hc, hxc⟩
  have hEY_card_le : ((E ∩ Y_zone).card : ℝ) ≤ (3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
    have hnat : (E ∩ Y_zone).card ≤ S₁.card * (3 * q) ^ d.toNat := by
      calc
        (E ∩ Y_zone).card ≤ U₁.card := Finset.card_le_card hcov
        _ ≤ ∑ c ∈ S₁, (enlarged d L q c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ S₁, (3 * q) ^ d.toNat :=
            Finset.sum_le_sum fun c hc =>
              enlarged_card_le D.positive D.divides (Finset.mem_filter.mp (hS₁ hc)).1
        _ = S₁.card * (3 * q) ^ d.toNat := by rw [Finset.sum_const, smul_eq_mul]
    have hr : ((E ∩ Y_zone).card : ℝ) ≤ (S₁.card : ℝ) * (3 * (q : ℝ)) ^ d.toNat := by
      exact_mod_cast hnat
    linarith [show (S₁.card : ℝ) * (3 * (q : ℝ)) ^ d.toNat =
      (3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) by rw [mul_pow]; ring]
  have hU₁_bd_le : ((boundary d L U₁).card : ℝ) ≤
      ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) *
        (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
    have hnat : (boundary d L U₁).card ≤
        S₁.card * (3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1))) := by
      calc
        (boundary d L U₁).card ≤ ∑ c ∈ S₁, (boundary d L (enlarged d L q c)).card :=
          boundary_biUnion_card_le _ _
        _ ≤ ∑ _c ∈ S₁, 3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1)) :=
          Finset.sum_le_sum fun c hc =>
            enlarged_boundary_card_le D.positive D.divides hqL
              (Finset.mem_filter.mp (hS₁ hc)).1
        _ = S₁.card * (3 ^ d.toNat * (2 * d.toNat * q ^ (d.toNat - 1))) := by
          rw [Finset.sum_const, smul_eq_mul]
    have hr : ((boundary d L U₁).card : ℝ) ≤
        ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) *
          (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) := by
      have h1 : ((boundary d L U₁).card : ℝ) ≤
          (S₁.card : ℝ) * ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ) * (q : ℝ) ^ (d.toNat - 1))) := by
        exact_mod_cast hnat
      linarith
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast D.positive
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hq_pow : (q : ℝ) ^ d.toNat = (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
      have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    have hql : (q : ℝ) ^ (d.toNat - 1) ≤ ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat := by
      rw [hq_pow]
      have heq : ((l : ℝ) / (q : ℝ)) * ((q : ℝ) * (q : ℝ) ^ (d.toNat - 1)) =
          (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by field_simp [hq_pos.ne']
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) hl1
    exact hr.trans (by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hql (show 0 ≤ (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) by positivity))
        (Nat.cast_nonneg S₁.card)
      linarith)
  have hE_bd_le : ((boundary d L E).card : ℝ) ≤
      2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
    have h1 := surface_boundary_card_le D.positive hA I S_surf hrim hplanes
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc
      ((boundary d L E).card : ℝ)
        ≤ 2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := h1
      _ = 1 * (2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by ring
      _ ≤ (l : ℝ) * (2 * (d.toNat : ℝ) * A * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = 2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by ring
  have hper_v := exterior_exchange_fixed hl h4lL hτ₀ E Y_zone U₁ hcov hU₁_sub_Y f
  -- Take `(unifSiteLaw d L).mean` over `v`
  unfold labelMean
  have hmean_all := ((unifSiteLaw d L).mean_le fun v _ => hper_v v)
  rw [(unifSiteLaw d L).mean_add, (unifSiteLaw d L).mean_const] at hmean_all
  have hmean_err :
      (unifSiteLaw d L).mean (fun v =>
        (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
          d.toReal * ((((E ∩ Y_zone).filter fun z =>
            ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f) ≤
      max C_nv C_sf * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
        (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) * nsq f +
      4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) * nsq f := by
    have hwall_m := mean_wallBondsFrom_card_le hl h2lL (E ∩ Y_zone)
    have hcut_m : (unifSiteLaw d L).mean (fun v =>
        (((E ∩ Y_zone).filter fun z =>
          ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) ≤
        (3 ^ d.toNat * 3 ^ d.toNat * (d.toNat : ℝ) * 10) *
          (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S₁.card : ℝ) +
        (3 ^ d.toNat * (d.toNat : ℝ) * 5) *
          A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
      refine ((unifSiteLaw d L).mean_le fun v _ =>
        cutZone_card_le D hl h2lq hqL h4lL hA I S₁ S_surf hS₁ hcov hS_surf hrim hplanes v).trans ?_
      rw [(unifSiteLaw d L).mean_const]
    have hpull_nsq :
        (unifSiteLaw d L).mean (fun v =>
          (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
            (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
            d.toReal * ((((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
            d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
            4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f) =
        (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * (unifSiteLaw d L).mean
            (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (unifSiteLaw d L).mean (fun v =>
            (((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
      have hfun :
          (fun v => (((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
            (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
            d.toReal * ((((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
            d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
            4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f) =
          fun v => nsq f * ((((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
              d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
              4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) +
            ((3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
              d.toReal * ((((E ∩ Y_zone).filter fun z =>
                ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)))) := by
        funext v; ring
      rw [hfun, (unifSiteLaw d L).mean_scale, (unifSiteLaw d L).mean_add,
        (unifSiteLaw d L).mean_const, (unifSiteLaw d L).mean_add,
        (unifSiteLaw d L).mean_scale, (unifSiteLaw d L).mean_scale]
      ring
    rw [hpull_nsq]
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast D.positive
    have hq_pow : (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) = ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat := by
      have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
      have hqp : (q : ℝ) ^ d.toNat = (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd1]
      rw [hqp]; field_simp [hq_pos.ne']
    have hcoef_le :
        ((boundary d L E).card : ℝ) + 3 * ((boundary d L U₁).card : ℝ) +
          (3 / 2) * (unifSiteLaw d L).mean
            (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) +
          d.toReal * (unifSiteLaw d L).mean (fun v =>
            (((E ∩ Y_zone).filter fun z =>
              ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
          d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) ≤
        max C_nv C_sf * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
          (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
      have hN_pos : (0 : ℝ) < N_read := by exact_mod_cast (by omega : 0 < N_read)
      have hw1 : (3 / 2) * (unifSiteLaw d L).mean
          (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ)) ≤
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
        calc
          (3 / 2) * (unifSiteLaw d L).mean
              (fun v => ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ))
            ≤ (3 / 2) * ((2 * d.toReal / (l : ℝ)) * ((E ∩ Y_zone).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hwall_m (by norm_num)
          _ ≤ (3 / 2) * ((2 * d.toReal / (l : ℝ)) *
                ((3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hEY_card_le (by positivity)) (by norm_num)
          _ = (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
                (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by ring
      have hc1 : d.toReal * (unifSiteLaw d L).mean (fun v =>
          (((E ∩ Y_zone).filter fun z =>
            ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) ≤
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hcut_m hd_pos.le).trans (le_of_eq ?_)
        linear_combination
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            (S₁.card : ℝ) * hq_pow
      have ht1 : d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) ≤
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by
        have hτ : τ₀ ≤ 3 * (τ₀ + 1 / (N_read : ℝ)) := by
          linarith only [hτ₀, show (0 : ℝ) ≤ 1 / (N_read : ℝ) by positivity]
        calc
          d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ)
            ≤ d.toReal * (3 * (τ₀ + 1 / (N_read : ℝ))) *
                ((3 : ℝ) ^ d.toNat * (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hτ hd_pos.le) hEY_card_le
                (Nat.cast_nonneg _) (by positivity)
          _ = (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
                (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by ring
      have hnv_le_max : C_nv ≤ max C_nv C_sf := le_max_left _ _
      have hsf_le_max : C_sf ≤ max C_nv C_sf := le_max_right _ _
      have hS₁_sum :
          3 * (((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) +
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
            ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
          (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) ≤
          max C_nv C_sf * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ)) := by
        have hpos_qS : 0 ≤ (q : ℝ) ^ d.toNat * (S₁.card : ℝ) := by positivity
        have hinner :
            3 * ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) * ((l : ℝ) / (q : ℝ)) +
            (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (1 / (l : ℝ)) +
            d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) *
              ((l : ℝ) / (q : ℝ)) +
            (3 * d.toReal * (3 : ℝ) ^ d.toNat) * (τ₀ + 1 / (N_read : ℝ)) ≤
            max C_nv C_sf * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) := by
          have ht_nn : 0 ≤ τ₀ + 1 / (N_read : ℝ) := by positivity
          have hl_nn : 0 ≤ 1 / (l : ℝ) := by positivity
          have hq_nn : 0 ≤ (l : ℝ) / (q : ℝ) := by positivity
          have hc_a : 3 * d.toReal * (3 : ℝ) ^ d.toNat ≤ max C_nv C_sf :=
            le_trans (by
              dsimp only [C_nv]
              have hnn : 0 ≤ 3 * (3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ)) +
                d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) := by
                positivity
              linarith only [hnn]) hnv_le_max
          have hc_c : 3 * ((3 : ℝ) ^ d.toNat * (2 * (d.toNat : ℝ))) +
              d.toReal * ((3 : ℝ) ^ d.toNat * (3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 10) ≤
              max C_nv C_sf :=
            le_trans (by
              dsimp only [C_nv]
              have hnn : 0 ≤ 3 * d.toReal * (3 : ℝ) ^ d.toNat := by positivity
              linarith only [hnn]) hnv_le_max
          have m1 := mul_le_mul_of_nonneg_right hc_a ht_nn
          have m2 := mul_le_mul_of_nonneg_right hc_a hl_nn
          have m3 := mul_le_mul_of_nonneg_right hc_c hq_nn
          have hsum123 := add_le_add (add_le_add m1 m2) m3
          refine le_trans (le_of_eq (by ring)) (hsum123.trans (le_of_eq (by ring)))
        refine le_trans (le_of_eq ?_)
          ((mul_le_mul_of_nonneg_right hinner hpos_qS).trans (le_of_eq (by ring)))
        ring
      have hSf_sum :
          2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) +
          d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) ≤
          max C_nv C_sf * (A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) := by
        have hpos_sf : 0 ≤ A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
          positivity
        have hm := mul_le_mul_of_nonneg_right hsf_le_max hpos_sf
        have heq_sf : C_sf * (A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) =
            2 * (d.toNat : ℝ) * A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) +
            d.toReal * ((3 : ℝ) ^ d.toNat * (d.toNat : ℝ) * 5) *
              A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ) := by
          dsimp only [C_sf]; ring
        rw [← heq_sf]
        exact hm
      have h3U := mul_le_mul_of_nonneg_left hU₁_bd_le (show (0 : ℝ) ≤ 3 by norm_num)
      have hadd_all := add_le_add (add_le_add (add_le_add (add_le_add hE_bd_le h3U) hw1) hc1) ht1
      have hadd_rhs := add_le_add hS₁_sum hSf_sum
      linarith only [hadd_all, hadd_rhs]
    have hm := mul_le_mul_of_nonneg_right hcoef_le (nsq_nonneg f)
    linarith only [hm]
  linarith only [hmean_all, hmean_err]

end WeakExchange.Flex
