-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from Outside.lean and OutsideCells.lean for rectangular partitions and smooth readings.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLaw
public import WeakExchange.FlexMeanLaw
public import WeakExchange.FlexMoments
public import WeakExchange.FlexFixed
public import WeakExchange.FlexLeakLaw
public import WeakExchange.FlexExchange
public import WeakExchange.FlexStepThree
import all WeakExchange.Outside
import Mathlib

/-! # Proposition 4.6 for translated rectangular partitions

The reading law depends on `τ₀`. The integer `N_read` bounds the reading cost and
appears only in the numerical estimates. The reduction constant and the volume
threshold are uniform over the choice of mesh.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! The three input estimates are stated separately so the interface checks
can verify their mesh and reading parameters independently. -/

def ReductionStepOne (d : Dim) : Prop :=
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
        exchangeDensity d.toNat * (Iᶜ.card : ℝ) * nsq f - singlets d Iᶜ f

def ReductionStepThree : Prop :=
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid .d3 L q) (W : Window)
        {J b τ₀ R δ' C_II r L_ϕ : ℝ} {u : Sites .d3 L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        0 < τ₀ →
        Reading.readBondConst .d3 δ' τ₀ ≤ (1 + 1 / δ') * 32 * (N_read : ℝ) ^ 2 →
        0 < R → 0 < δ' → δ' ≤ 1 → 0 ≤ C_II → 0 ≤ L_ϕ →
        (loopLen 3 (2 * l) : ℝ) ≤ r →
        SpinLabelOneBodyFixedShift L l W R δ' C_II r L_ϕ →
        ∀ (A : Region .d3 L) (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
        ∀ {f : Wave .d3 L},
        (∀ η, f η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
        labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) (nonVoidZone .d3 L q u) f
          (fun v s ω =>
            (scalePair
              (truncPair .d3 L l v
                (lowExchangeRegion .d3 L l τ₀ v (nonVoidZone .d3 L q u) s)
                (readWave .d3 L l τ₀ v (nonVoidZone .d3 L q u) s f) ω)
              ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + C₃ * (1 + C_II) * δ' +
          (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
        ((C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2) * weightedOccupation ϕ f +
        (C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2) *
          occupation .d3 (thicken .d3 r A) f

def ReductionOutsideBound (d : Dim) : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid d L q)
        {J b τ₀ R r L_ϕ : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L →
        20 * (2 * l + 2) ≤ L →
        0 < τ₀ → 0 < R → 0 ≤ L_ϕ →
        (loopLen d.toNat (2 * l) : ℝ) ≤ r →
        ∀ (v : Sites d L) (A : Region d L)
        (ϕ : Sites d L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
        ∀ {f : Wave d L},
        (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) →
        (∑ s : Outcome d L l τ₀ v,
          ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v (nonVoidZone d L q u) s f) ω *
            (scalePair (rawPair d L l v (readWave d L l τ₀ v (nonVoidZone d L q u) s f) ω)
              ϕ hϕ).localTrace
              (lowExchangeRegion d L l τ₀ v (nonVoidZone d L q u) s)ᶜ
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
          (C / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f

set_option maxHeartbeats 3200000 in
open Classical in
/-- Proposition 4.6 on a finite torus. The cost of cutting the torus is
`(12 * L² / R³) * nsq f` for every rectangular mesh. -/
theorem proposition_4_6_finite :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid .d3 L q) (W : Window)
        {J b R m μ δ δ' τ₀ A C_II C_φ C_ψ : ℝ} {u : Sites .d3 L → Kind},
        1 / 2 ≤ W.α →
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        (loopLen 3 (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → R = polaronR .d3 (4 / J) → (W.s : ℝ) ≤ R →
        0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ₀ →
        Reading.readBondConst .d3 δ' τ₀ ≤ (1 + 1 / δ') * 32 * (N_read : ℝ) ^ 2 →
        0 ≤ A → 0 ≤ C_II → 0 ≤ C_φ → 0 ≤ C_ψ →
        SpinLabelOneBodyFixedShift L l W R δ' C_II (loopLen 3 (2 * l) : ℝ) ((C_φ + C_ψ) / (q : ℝ)) →
        |m - R ^ 2 * μ| ≤ δ' →
        (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' +
            (C_red / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
          |R ^ 2 * μ| * (C_red / τ₀) * ((l : ℝ) / R) ^ 2 ≤ 1 - δ' →
        τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) +
          (1 + C_II) * δ' +
          ((1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (1 + C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) ≤ δ →
        ∀ (π : Law (Region .d3 L))
          (ψ ψt : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
        (∀ x, ψt x ≠ 0 → extProfile π x = 1) →
        ∀ (S₂ : Finset (Sites .d3 L)), S₂ ⊆ corners .d3 L q →
        (∀ I, 0 < π.weight I →
          (∀ x ∈ rim .d3 I ∪ rim .d3 Iᶜ, siteCorner q x ∈ S₂) ∧
          (∀ z ∈ S₂, ∀ j, ((planes .d3 I (cube q z) j).card : ℝ) ≤ A)) →
        (∀ x, x ∉ S₂.biUnion (cube q) →
          (∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x) ∧
          (∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
            extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
            extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)) →
        (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
          |extProfile π y - extProfile π x| ≤ C_φ / (q : ℝ)) →
        (∀ x ∈ S₂.biUnion (cube q),
          |∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d3.toNat L).Adj x y),
            (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) →
        (∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
          |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
            extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
            2 * extProfile π z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) →
        (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
          |ψ y - ψ x| ≤ C_ψ / (q : ℝ) ∧ |ψt y - ψt x| ≤ C_ψ / (q : ℝ)) →
        ∀ {f : Wave .d3 L},
        (∀ η, f η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
        π.mean (fun I =>
          labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) (nonVoidZone .d3 L q u) f
            (fun v s ω =>
              (1 - δ) *
                (scalePair
                  (truncPair .d3 L l v
                    (lowExchangeRegion .d3 L l τ₀ v (nonVoidZone .d3 L q u) s)
                    (readWave .d3 L l τ₀ v (nonVoidZone .d3 L q u) s f) ω)
                  ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair
                  (truncPair .d3 L l v
                    (lowExchangeRegion .d3 L l τ₀ v (nonVoidZone .d3 L q u) s)
                    (readWave .d3 L l τ₀ v (nonVoidZone .d3 L q u) s f) ω)
                  ψ hψ).q W R Iᶜ)) +
          weightedKinetic .d3 R ψt f - m * weightedOccupation ψt f -
          C_red * (1 + |R ^ 2 * μ|) * δ * ((q : ℝ) / R) ^ 3 *
            cubeWeight D J f (extNonVoidCubes .d3 L q π u) -
          C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * ((l : ℝ) / R) * ((q : ℝ) / R)) *
            ((q : ℝ) / R) * cubeWeight D J f S₂ -
          (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
        π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) := by
  obtain ⟨C₁, hC₁, hstep1⟩ := (Flex.exterior_exchange_step1 .d3 : ReductionStepOne .d3)
  obtain ⟨C₃, hC₃, hstep3⟩ := (Flex.step3_truncPair_qbar_le : ReductionStepThree)
  obtain ⟨C₄₄, hC₄₄, hout44⟩ :=
    (Flex.weighted_outside_nonVoidZone_le .d3 : ReductionOutsideBound .d3)
  have hρ3 := Sec1.rhoStarConst_pos .d3
  let M_occ : ℝ := 8 * rhoStarConst .d3
  have hM_occ : 0 < M_occ := by dsimp only [M_occ]; positivity
  let C_red : ℝ := max (max C₁ (max C₃ C₄₄))
    (max ((C₁ + C₃ + 13 * C₄₄ + 16) * (1 + M_occ)) (24 * (1 + M_occ)))
  refine ⟨C_red, by positivity, ?_⟩
  intro _ L q l N_read _ _ D W J b R m μ δ δ' τ₀ A C_II C_φ C_ψ u
    hα hN hl h2lq hqL hL hloop_q hJ hR_eq hWsR hδ hδ1 hδ' hδ'1 hτ₀ hbond hA hC_II hCφ hCψ
    hII hm_slope hkin_abs hsmall
    π ψ ψt hψ hpart hsupp_ψt S₂ hS₂ hsurf_I hloc_S₂ hφ_lip hφ_lap hφ_d2 hψ_lip f hfits
  have hR : 0 < R := hR_eq ▸ polaronR_pos .d3 (show 0 < 4 / J by positivity)
  have hWs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
  have hRWs_one : 1 ≤ (R / (W.s : ℝ)) ^ 2 := by
    have h1 : 1 ≤ R / (W.s : ℝ) := (one_le_div hWs_pos).mpr hWsR
    nlinarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast D.positive
  let s₁ : ℝ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := div_pos hq_pos hR
  have hs₁R : s₁ * R = (q : ℝ) := div_mul_cancel₀ _ hR.ne'
  have hs₁_width : width .d3 J q = s₁ := by
    unfold width; dsimp only [s₁]; rw [hR_eq]
  have h4lL : 4 * l + 1 < L := by omega
  let Y_zone := nonVoidZone .d3 L q u
  let S₁ := extNonVoidCubes .d3 L q π u
  let S₂_reg := S₂.biUnion (cube q)
  let ϕ : Sites .d3 L → ℝ := fun x => extProfile π x * ψ x
  have hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (extProfile_nonneg π x) (hψ x).1,
     (mul_le_of_le_one_right (extProfile_nonneg π x) (hψ x).2).trans (extProfile_le_one π x)⟩
  open Classical in
  let A_supp : Region .d3 L := Finset.univ.filter fun x => ϕ x ≠ 0
  have hA_ext : ∀ x ∈ A_supp, extProfile π x ≠ 0 := by
    intro x hx h0
    exact (Finset.mem_filter.mp hx).2 (by dsimp only [ϕ]; rw [h0, zero_mul])
  have hϕ_lip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y →
      |ϕ y - ϕ x| ≤ (C_φ + C_ψ) / (q : ℝ) := by
    intro x y hadj
    by_cases hxS : x ∈ S₂_reg
    · have h1 := hφ_lip x hxS y hadj
      have h2 := (hψ_lip x hxS y hadj).1
      have hdecomp : ϕ y - ϕ x =
          (extProfile π y - extProfile π x) * ψ y + extProfile π x * (ψ y - ψ x) := by
        dsimp only [ϕ]; ring
      rw [hdecomp]
      calc
        |(extProfile π y - extProfile π x) * ψ y + extProfile π x * (ψ y - ψ x)|
          ≤ |(extProfile π y - extProfile π x) * ψ y| + |extProfile π x * (ψ y - ψ x)| :=
            abs_add_le _ _
        _ = |extProfile π y - extProfile π x| * |ψ y| + |extProfile π x| * |ψ y - ψ x| := by
            rw [abs_mul, abs_mul]
        _ ≤ (C_φ / (q : ℝ)) * 1 + 1 * (C_ψ / (q : ℝ)) := by
            refine add_le_add
              (mul_le_mul h1 (by rw [abs_of_nonneg (hψ y).1]; exact (hψ y).2)
                (abs_nonneg _) (by positivity))
              (mul_le_mul (by rw [abs_of_nonneg (extProfile_nonneg π x)]; exact extProfile_le_one π x)
                h2 (abs_nonneg _) zero_le_one)
        _ = (C_φ + C_ψ) / (q : ℝ) := by ring
    · obtain ⟨he1, he2, _⟩ := (hloc_S₂ x hxS).1 y hadj
      dsimp only [ϕ]; rw [he1, he2, sub_self, abs_zero]
      positivity
  obtain ⟨hocc_th_S₁, hocc_A_S₁⟩ :=
    occupation_thicken_le_extNonVoidCubes D hqL hJ
      (r := (loopLen 3 (2 * l) : ℝ)) (Nat.cast_nonneg _) hloop_q π hA_ext hfits
  rw [hs₁_width] at hocc_th_S₁ hocc_A_S₁
  have h23_M : (2 : ℝ) ^ Dim.d3.toNat * rhoStarConst .d3 = M_occ := by
    dsimp only [M_occ, Dim.toNat]; norm_num
  have hwo_ϕ_S₁ : weightedOccupation ϕ f ≤ M_occ * s₁ ^ 3 * cubeWeight D J f S₁ := by
    refine (weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) A_supp
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) f).trans ?_
    rw [h23_M] at hocc_A_S₁
    exact hocc_A_S₁
  have hocc_th_S₁' :
      occupation .d3 (thicken .d3 (loopLen 3 (2 * l) : ℝ) A_supp) f ≤
        M_occ * s₁ ^ 3 * cubeWeight D J f S₁ := by
    rw [h23_M] at hocc_th_S₁
    exact hocc_th_S₁
  have hocc_S₂ : occupation .d3 S₂_reg f ≤ M_occ * s₁ ^ 3 * cubeWeight D J f S₂ := by
    have h1 := occupation_biUnion_le_cubeWeight D hJ f hS₂
    rw [hs₁_width, h23_M] at h1
    exact h1
  have hcw_S₁_nn := cubeWeight_nonneg D hJ f S₁
  have hcw_S₂_nn := cubeWeight_nonneg D hJ f S₂
  have hcard_S₁ := card_mul_nsq_le_cubeWeight D hJ f S₁
  have hcard_S₂ := card_mul_nsq_le_cubeWeight D hJ f S₂
  -- 1. Step 1 averaged over `I ~ π` and divided by `R^3`
  have h1_mean :
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s _ => π.mean (fun I =>
          exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)) -
      C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
        cubeWeight D J f S₁ -
      C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
      (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
      π.mean (fun I =>
        exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3) := by
    have hswap1 := labelMean_comm_lawMean (l := l) (τ := τ₀) π (unifSiteLaw .d3 L) Y_zone f
      (fun I v s _ => exchangeDensity 3 *
        (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)
      (fun I v s => ((integral_spinLabelWeight v _).1).mul_const _)
    rw [← hswap1]
    have hper_I : ∀ I : Region .d3 L, 0 < π.weight I →
        labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
          (fun v s _ => exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3) -
        C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
          cubeWeight D J f S₁ -
        C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
        (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
        exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3 := by
      intro I hI
      have hs1 := hstep1 L q l N_read D hN hl h2lq hqL h4lL hτ₀ hA
        I S₁ S₂ (extNonVoidCubes_subset_nonVoidCubes π u)
        (inter_nonVoidZone_subset_extNonVoidCubes π u hI) hS₂
        (hsurf_I I hI).1 (hsurf_I I hI).2 f
      have hdiv := div_le_div_of_nonneg_right hs1 (pow_nonneg hR.le 3)
      have hlm_div :
          labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ)) / R ^ 3 =
          labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3) := by
        simp_rw [div_eq_inv_mul (a := exchangeDensity 3 * _), labelMean_scale]
        ring
      have herr1 :
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ 3 * ((S₁.card : ℝ) * nsq f) / R ^ 3 ≤
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
            cubeWeight D J f S₁ := by
        calc
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
              (q : ℝ) ^ 3 * ((S₁.card : ℝ) * nsq f) / R ^ 3
            ≤ C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
                (q : ℝ) ^ 3 * cubeWeight D J f S₁ / R ^ 3 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard_S₁ (by positivity)) (by positivity)
          _ = C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
                cubeWeight D J f S₁ := by
              dsimp only [s₁]; rw [div_pow]; field_simp [hR.ne']
      have herr2 :
          C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * ((S₂.card : ℝ) * nsq f)) / R ^ 3 ≤
            C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ := by
        calc
          C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * ((S₂.card : ℝ) * nsq f)) / R ^ 3
            ≤ C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * cubeWeight D J f S₂) / R ^ 3 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcard_S₂ (by positivity)) hC₁.le) (by positivity)
          _ = C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ := by
              dsimp only [s₁]; rw [div_pow]; field_simp [hR.ne']
      have hd3 : Dim.d3.toNat = 3 ∧ Dim.d3.toReal = 3 := ⟨rfl, rfl⟩
      simp only [hd3.1, hd3.2, show 3 - 1 = 2 from rfl] at hdiv
      have hsplit_div :
          (labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ)) -
            C₁ * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
              (q : ℝ) ^ 3 * (S₁.card : ℝ) +
              A * (l : ℝ) * (q : ℝ) ^ 2 * (S₂.card : ℝ)) * nsq f -
            4 * 3 * (L : ℝ) ^ 2 * nsq f) / R ^ 3 =
          labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ)) / R ^ 3 -
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ 3 * ((S₁.card : ℝ) * nsq f) / R ^ 3 -
          C₁ * (A * (l : ℝ) * (q : ℝ) ^ 2 * ((S₂.card : ℝ) * nsq f)) / R ^ 3 -
          (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f := by ring
      have hrhs_div :
          (exchangeDensity 3 * (Iᶜ.card : ℝ) * nsq f - singlets .d3 Iᶜ f) / R ^ 3 =
            exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3 := by
        ring
      rw [hsplit_div, hlm_div, hrhs_div] at hdiv
      linarith only [hdiv, herr1, herr2]
    have hm := π.mean_le hper_I
    have hsub_mean :
        π.mean (fun I =>
          labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3) -
          C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
            cubeWeight D J f S₁ -
          C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
          (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f) =
        π.mean (fun I =>
          labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
            (fun v s _ => exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)) -
        C₁ * (τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 3 *
          cubeWeight D J f S₁ -
        C₁ * A * ((l : ℝ) / R) * s₁ ^ 2 * cubeWeight D J f S₂ -
        (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f := by
      unfold Law.mean
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.total, one_mul]
    rwa [hsub_mean] at hm
  -- 2. Step 2 many-body kinetic cutoffs (`mean_kineticTouching_ge_cutoffs`)
  have h2_kin :
      (1 - δ') * weightedKinetic .d3 R ϕ f + weightedKinetic .d3 R ψt f -
        ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cubeWeight D J f S₂ ≤
      π.mean (fun I => R ^ 2 * kineticTouching .d3 Iᶜ f) := by
    have hk0 := mean_kineticTouching_ge_cutoffs π R hR hs₁_pos hδ'.le hCφ hCψ ψ ψt
      hpart hsupp_ψt S₂_reg
      (fun x hx y hadj => (hloc_S₂ x hx).1 y hadj)
      (fun x hx y hadj => by rw [hs₁R]; exact hφ_lip x hx y hadj)
      (fun x hx => by rw [hs₁R]; exact hφ_lap x hx)
      (fun x hx y hadj => by rw [hs₁R]; exact hψ_lip x hx y hadj) f
    have hd3 : Dim.d3.toReal = 3 := rfl
    rw [hd3] at hk0
    have herr_k :
        ((C_φ / 2 + 3 * C_φ ^ 2 + 2 * 3 * C_ψ ^ 2) / s₁ ^ 2) * occupation .d3 S₂_reg f ≤
          ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cubeWeight D J f S₂ := by
      calc
        ((C_φ / 2 + 3 * C_φ ^ 2 + 2 * 3 * C_ψ ^ 2) / s₁ ^ 2) * occupation .d3 S₂_reg f
          ≤ ((C_φ / 2 + 3 * C_φ ^ 2 + 2 * 3 * C_ψ ^ 2) / s₁ ^ 2) *
              (M_occ * s₁ ^ 3 * cubeWeight D J f S₂) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = ((C_φ / 2 + 3 * C_φ ^ 2 + 6 * C_ψ ^ 2) * M_occ) * s₁ * cubeWeight D J f S₂ := by
            field_simp [hs₁_pos.ne']; ring
    linarith only [hk0, herr_k]
  -- 3. Step 2 one-body reverse cutoff (`qbar_exterior_psi_mean_le`) + Step 3 (`step3_truncPair_qbar_le`)
  have h23_qbar :
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair
            (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω)
            ψ hψ).qbar W R Iᶜ)) ≤
      (1 + C₃ * (1 + C_II) * δ' +
        (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
      (C₃ * (1 + C_II) * δ' +
        (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
        (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
          ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
        (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
      ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂ := by
    have hqb_step2 : ∀ v s ω,
        π.mean (fun I =>
          (scalePair
            (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω)
            ψ hψ).qbar W R Iᶜ) ≤
        (scalePair
          (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω)
          ϕ hϕ).qbar W R Finset.univ +
        (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) *
          (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω).localTrace S₂_reg := by
      intro v s ω
      have hq1 := qbar_exterior_psi_mean_le π
        (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
          (readWave .d3 L l τ₀ v Y_zone s f) ω)
        ψ hψ W hα R (B₂ := C_φ / (q : ℝ) ^ 2) (by positivity) S₂_reg
        (fun x hx a t ht => (hloc_S₂ x hx).2 a t ht) hφ_d2
      have htr_le :
          (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω).localTrace S₂_reg ≤
          (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω).localTrace S₂_reg := by
        unfold Pair.localTrace
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
        rw [truncPair_Γ_apply, rawPair_Γ]
        split_ifs
        · exact le_rfl
        · simp only [Complex.zero_re]
          have hnn := (Complex.nonneg_iff.mp
            ((rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω).positive.diag_nonneg
              (i := (x, i)))).1
          rwa [rawPair_Γ] at hnn
      have hm := mul_le_mul_of_nonneg_left htr_le
        (show 0 ≤ (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) by positivity)
      linarith only [hq1, hm]
    have hint_lhs : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) =
          fun ω => ∑ I : Region .d3 L, π.weight I *
            (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ) := by
        funext ω; unfold Law.mean; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun I _ =>
        ((integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ψ hψ W R 0 Iᶜ).2.2.1).const_mul _
    have hint_rhs1 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ)
          (allMeasure (Sites .d3 L) (Sites .d3 L)) :=
      fun v s => (integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ϕ hϕ W R 0 Finset.univ).2.2.1
    have hint_rhs2 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            ((3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) *
              (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω).localTrace S₂_reg))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have hu1 : ∀ x : Sites .d3 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        fun _ => Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩
      have h1 := ((integrable_spinLabelWeight_scalePair_rawPair (l := l) v
        (readWave .d3 L l τ₀ v Y_zone s f) (fun _ => 1) hu1
        W R 0 S₂_reg).1).const_mul ((3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2))
      refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [scalePair_localTrace]
      simp only [one_pow, one_mul, Pair.localTrace]
      ring
    have hlm_le := labelMean_le (unifSiteLaw .d3 L) Y_zone f _ _
      hint_lhs (fun v s => ((hint_rhs1 v s).add (hint_rhs2 v s)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
      (fun v s ω _ => hqb_step2 v s ω)
    rw [labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hint_rhs1 hint_rhs2,
      labelMean_scale, labelMean_rawPair_localTrace hτ₀ (unifSiteLaw .d3 L) Y_zone S₂_reg f] at hlm_le
    have hs3 := hstep3 L q l N_read D W hN hl h2lq hqL hL hτ₀ hbond hR hδ' hδ'1 hC_II
      (L_ϕ := (C_φ + C_ψ) / (q : ℝ)) (r := (loopLen 3 (2 * l) : ℝ))
      (by positivity) le_rfl hII A_supp ϕ hϕ
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) hϕ_lip hfits
    have hs3_S₁ :
        labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
          (fun v s ω =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + C₃ * (1 + C_II) * δ' +
          (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
        (C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
      have h1 := mul_le_mul_of_nonneg_left hwo_ϕ_S₁
        (show 0 ≤ (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hocc_th_S₁'
        (show 0 ≤ C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
          (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 by positivity)
      have hdiv_sq : (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
          (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 =
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) := by rw [div_pow]; ring
      rw [hdiv_sq] at hs3 h2
      linarith only [hs3, h1, h2]
    have hs2_S₂ :
        (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) * occupation .d3 S₂_reg f ≤
          ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂ := by
      calc
        (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) * occupation .d3 S₂_reg f
          ≤ (3 / 2) * R ^ 2 * (C_φ / (q : ℝ) ^ 2) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₂) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂ := by
            dsimp only [s₁]; rw [div_pow]; field_simp [hR.ne', hq_pos.ne']
    linarith only [hlm_le, hs3_S₁, hs2_S₂]
  -- 4. Step 4 chemical-potential and `Ωᶜ` hole-count comparison
  have h4_trace_id : ∀ v s ω,
      π.mean (fun I =>
        (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
          (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ) +
      (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
        (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ =
      (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
        Finset.univ := by
    intro v s ω
    let Ω_s := lowExchangeRegion .d3 L l τ₀ v Y_zone s
    let p_raw := rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω
    let p_tr := truncPair .d3 L l v Ω_s (readWave .d3 L l τ₀ v Y_zone s f) ω
    rw [mean_localTrace_compl π (scalePair p_tr ψ hψ), scalePair_scalePair]
    change (scalePair p_tr ϕ hϕ).localTrace Finset.univ +
      (scalePair p_raw ϕ hϕ).localTrace Ω_sᶜ =
      (scalePair p_raw ϕ hϕ).localTrace Finset.univ
    rw [scalePair_localTrace, scalePair_localTrace, scalePair_localTrace]
    have htr_diag : ∀ x : Sites .d3 L,
        ∑ i : Fin 2, (p_tr.Γ (x, i) (x, i)).re =
          if x ∈ Ω_s then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0 := by
      intro x
      by_cases hx : x ∈ Ω_s
      · simp [p_tr, p_raw, truncPair_Γ_apply, rawPair_Γ, hx]
      · simp [p_tr, truncPair_Γ_apply, hx]
    simp_rw [htr_diag]
    have hcompl_eq :
        (∑ x ∈ Ω_sᶜ, ϕ x ^ 2 * ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d3 L, ϕ x ^ 2 *
          (if x ∉ Ω_s then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0) := by
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [hcompl_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Ω_s <;> simp [hx]
  have hint_tr_Ic : ∀ v s,
      Integrable (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ))
        (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
    intro v s
    have heq : (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) =
        fun ω => ∑ I : Region .d3 L, π.weight I *
          (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ) := by
      funext ω; unfold Law.mean; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun I _ =>
      ((integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ψ hψ W R 0 Iᶜ).1).const_mul _
  have hint_raw_Ωc : ∀ v s,
      Integrable (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ)
        (allMeasure (Sites .d3 L) (Sites .d3 L)) :=
    fun v s => (integrable_spinLabelWeight_scalePair_rawPair (l := l) v _ ϕ hϕ W R 0 _).1
  have htr_sum_eq :
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω =>
          (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ) =
      weightedOccupation ϕ f := by
    rw [← labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hint_tr_Ic hint_raw_Ωc]
    simp_rw [h4_trace_id]
    exact labelMean_scalePair_rawPair_localTrace hτ₀ (unifSiteLaw .d3 L) Y_zone ϕ hϕ f
  have hΩc_nn : 0 ≤ labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω =>
        (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
          (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ) := by
    unfold labelMean
    refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
      (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
        mul_nonneg (spinLabelWeight_nonneg v _ ω) ?_)
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp ((scalePair _ ϕ hϕ).positive.diag_nonneg (i := (x, i)))).1
  have htr_Ic_nn : 0 ≤ labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω => π.mean (fun I =>
        (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
          (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) := by
    unfold labelMean
    refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
      (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
        mul_nonneg (spinLabelWeight_nonneg v _ ω)
          (Finset.sum_nonneg fun I _ => mul_nonneg (π.nonnegative I) ?_))
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp ((scalePair _ ψ hψ).positive.diag_nonneg (i := (x, i)))).1
  have hΩc_le :
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω =>
          (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ) ≤
      (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
        ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
          13 / (τ₀ * (N_read : ℝ))) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
    unfold labelMean
    have hper_v_44 : ∀ v : Sites .d3 L,
        (∑ s : Outcome .d3 L l τ₀ v,
          ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
              (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
        (C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
            13 / (τ₀ * (N_read : ℝ))) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
      intro v
      have hv := hout44 L q l N_read D hN hl h2lq hqL hL hτ₀ hR
        (L_ϕ := (C_φ + C_ψ) / (q : ℝ)) (r := (loopLen 3 (2 * l) : ℝ))
        (by positivity) le_rfl v A_supp ϕ hϕ
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
        (by simpa [Dim.toNat] using hϕ_lip) hfits
      have h1 := mul_le_mul_of_nonneg_left hocc_th_S₁'
        (show 0 ≤ (C₄₄ / τ₀) * (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hwo_ϕ_S₁
        (show 0 ≤ 13 / (τ₀ * (N_read : ℝ)) by positivity)
      have hsq : (C₄₄ / τ₀) * (l : ℝ) ^ 4 * ((C_φ + C_ψ) / (q : ℝ)) ^ 2 =
          (C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) := by rw [div_pow]; ring
      rw [hsq] at hv h1
      linarith only [hv, h1, h2]
    exact ((unifSiteLaw .d3 L).mean_le fun v _ => hper_v_44 v).trans
      (by rw [(unifSiteLaw .d3 L).mean_const])
  -- 5. Pointwise `excess_step4_lower` integrated via `labelMean` and swapped with `π.mean`
  have hexcess_int : ∀ I v s,
      Integrable (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          ((1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ))
        (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
    intro I v s
    have hi := integrable_spinLabelWeight_scalePair_truncPair (l := l) v
      (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
      (readWave .d3 L l τ₀ v Y_zone s f) ψ hψ W R μ Iᶜ
    have heq : (fun ω =>
        spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          ((1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) =
        fun ω => (1 - δ) *
          (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ) +
          (δ / 4) *
          (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ) := by
      funext ω; ring
    rw [heq]
    exact (hi.2.2.2.const_mul _).add (hi.2.1.const_mul _)
  rw [labelMean_comm_lawMean π (unifSiteLaw .d3 L) Y_zone f _ hexcess_int]
  have hstep4_lm :
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) ≤
      (1 - δ / 2) * labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) -
      R ^ 2 * μ * labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
      δ * |R ^ 2 * μ| * labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s ω => π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
      labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
        (fun v s _ => π.mean (fun I =>
          exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3)) := by
    have hint_lhs4 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              (1 - δ) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                  (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                  (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              (1 - δ) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                  (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                  (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) =
          fun ω => ∑ I : Region .d3 L, π.weight I *
            (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
              ((1 - δ) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                  (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
              (δ / 4) *
                (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                  (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ)) := by
        funext ω; unfold Law.mean; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun I _ => (hexcess_int I v s).const_mul _
    have hint_qb_Ic : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) =
          fun ω => ∑ I : Region .d3 L, π.weight I *
            (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ) := by
        funext ω; unfold Law.mean; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun I _ =>
        ((integrable_spinLabelWeight_scalePair_truncPair (l := l) v _ _ ψ hψ W R 0 Iᶜ).2.2.1).const_mul _
    have hint_ex_Ic : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            π.mean (fun I =>
              exchangeDensity 3 *
                (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) :=
      fun v s => ((integral_spinLabelWeight v _).1).mul_const _
    let RHS_fn : Observable .d3 L l τ₀ :=
      fun v s ω =>
        (1 - δ / 2) * π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ) +
        ((-R ^ 2 * μ + δ * |R ^ 2 * μ|) * π.mean (fun I =>
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ) +
        π.mean (fun I =>
          exchangeDensity 3 *
            (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3))
    have hint_RHS : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω * RHS_fn v s ω)
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      have heq : (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω * RHS_fn v s ω) =
          fun ω =>
            (1 - δ / 2) *
              (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
                π.mean (fun I =>
                  (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                    (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)) +
            ((-R ^ 2 * μ + δ * |R ^ 2 * μ|) *
              (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
                π.mean (fun I =>
                  (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                    (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
              (spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
                π.mean (fun I =>
                  exchangeDensity 3 *
                    (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3))) := by
        funext ω; dsimp only [RHS_fn]; ring
      rw [heq]
      exact ((hint_qb_Ic v s).const_mul _).add
        (((hint_tr_Ic v s).const_mul _).add (hint_ex_Ic v s))
    have hpt : ∀ v s ω,
        π.mean (fun I =>
          (1 - δ) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).excess W R μ Iᶜ +
          (δ / 4) *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).q W R Iᶜ) ≤
        RHS_fn v s ω := by
      intro v s ω
      let p_ψ := scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
        (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ
      have hI_le : ∀ I : Region .d3 L, 0 < π.weight I →
          (1 - δ) * p_ψ.excess W R μ Iᶜ + (δ / 4) * p_ψ.q W R Iᶜ ≤
          (1 - δ / 2) * p_ψ.qbar W R Iᶜ +
            (-R ^ 2 * μ + δ * |R ^ 2 * μ|) * p_ψ.localTrace Iᶜ +
            exchangeDensity 3 *
              (((lowExchangeRegion .d3 L l τ₀ v Y_zone s) ∩ Iᶜ).card : ℝ) / R ^ 3 := by
        intro I _
        have hex := excess_step4_lower p_ψ W hα (μ := μ) hR hδ.le Iᶜ
        have htr_nn : 0 ≤ p_ψ.localTrace Iᶜ :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
            (Complex.nonneg_iff.mp (p_ψ.positive.diag_nonneg (i := (x, i)))).1
        have habs_μ : δ * (R ^ 2 * μ) * p_ψ.localTrace Iᶜ ≤
            δ * |R ^ 2 * μ| * p_ψ.localTrace Iᶜ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le) htr_nn
        have hΩ_eq : p_ψ.Ω = lowExchangeRegion .d3 L l τ₀ v Y_zone s := by
          simp [p_ψ]
        rw [hΩ_eq] at hex
        dsimp only [Dim.toNat] at hex
        linarith only [hex, habs_μ]
      refine (π.mean_le hI_le).trans (le_of_eq ?_)
      dsimp only [RHS_fn, p_ψ]
      rw [π.mean_add, π.mean_add, π.mean_scale, π.mean_scale]
      ring
    refine (labelMean_le (unifSiteLaw .d3 L) Y_zone f _ RHS_fn
      hint_lhs4 hint_RHS (fun v s ω _ => hpt v s ω)).trans (le_of_eq ?_)
    dsimp only [RHS_fn]
    have hi1 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            ((1 - δ / 2) * π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).qbar W R Iᶜ)))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      simpa only [mul_left_comm] using (hint_qb_Ic v s).const_mul (1 - δ / 2)
    have hi2 : ∀ v s,
        Integrable (fun ω =>
          spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            ((-R ^ 2 * μ + δ * |R ^ 2 * μ|) * π.mean (fun I =>
              (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
                (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)))
          (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro v s
      simpa only [mul_left_comm] using (hint_tr_Ic v s).const_mul (-R ^ 2 * μ + δ * |R ^ 2 * μ|)
    rw [labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hi1
        (fun v s => ((hi2 v s).add (hint_ex_Ic v s)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)),
      labelMean_add (unifSiteLaw .d3 L) Y_zone f _ _ hi2 hint_ex_Ic,
      labelMean_scale, labelMean_scale]
    ring
  -- 6. Combine `exteriorGrand`, `mean_occupation_split`, and Steps 1–4!
  have hext_mean :
      π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) =
        π.mean (fun I => R ^ 2 * kineticTouching .d3 Iᶜ f) +
          π.mean (fun I =>
            exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3) -
          m * weightedOccupation ϕ f - m * weightedOccupation ψt f := by
    have hsplit_occ := mean_occupation_split π ψ ψt hpart hsupp_ψt f
    have h1 : π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) =
        π.mean (fun I => R ^ 2 * kineticTouching .d3 Iᶜ f) +
          π.mean (fun I =>
            exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3) -
          m * π.mean (fun I => occupation .d3 Iᶜ f) := by
      have hfun : (fun I : Region .d3 L => exteriorGrand .d3 R m Iᶜ f) =
          fun I => (R ^ 2 * kineticTouching .d3 Iᶜ f +
            (exchangeDensity 3 * (Iᶜ.card : ℝ) / R ^ 3 * nsq f - singlets .d3 Iᶜ f / R ^ 3)) +
            (-m) * occupation .d3 Iᶜ f := by
        funext I; unfold exteriorGrand; simp only [Dim.toNat]; ring
      rw [hfun, π.mean_add, π.mean_add, π.mean_scale (-m)]
      ring
    rw [h1, hsplit_occ]
    dsimp only [ϕ]
    ring
  rw [hext_mean]
  -- Bound the chemical-potential difference `- R^2 μ * tr_Ic + δ |R^2 μ| * tr_Ic + m * wo_ϕ`
  have hchem_diff :
      -R ^ 2 * μ * labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
          (fun v s ω => π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
        δ * |R ^ 2 * μ| * labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
          (fun v s ω => π.mean (fun I =>
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ)) +
        m * weightedOccupation ϕ f ≤
      |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2) * weightedKinetic .d3 R ϕ f +
        (δ' + δ * |R ^ 2 * μ| +
          |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
            13 / (τ₀ * (N_read : ℝ)))) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by
    let T_Ic := labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω => π.mean (fun I =>
        (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
          (readWave .d3 L l τ₀ v Y_zone s f) ω) ψ hψ).localTrace Iᶜ))
    let T_Ωc := labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) Y_zone f
      (fun v s ω =>
        (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
          (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ)
    change -R ^ 2 * μ * T_Ic + δ * |R ^ 2 * μ| * T_Ic + m * weightedOccupation ϕ f ≤ _
    have hT_eq : T_Ic = weightedOccupation ϕ f - T_Ωc := by linarith only [htr_sum_eq]
    have hT_le : T_Ic ≤ weightedOccupation ϕ f := by linarith only [htr_sum_eq, hΩc_nn]
    have hwo_nn : 0 ≤ weightedOccupation ϕ f := by linarith only [htr_Ic_nn, hT_le]
    have h1 : (m - R ^ 2 * μ) * weightedOccupation ϕ f ≤ δ' * weightedOccupation ϕ f :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm_slope) hwo_nn
    have h2 : R ^ 2 * μ * T_Ωc ≤ |R ^ 2 * μ| * T_Ωc :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hΩc_nn
    have h3 : δ * |R ^ 2 * μ| * T_Ic ≤ δ * |R ^ 2 * μ| * weightedOccupation ϕ f :=
      mul_le_mul_of_nonneg_left hT_le (by positivity)
    have h_first : -R ^ 2 * μ * T_Ic + m * weightedOccupation ϕ f =
        (m - R ^ 2 * μ) * weightedOccupation ϕ f + R ^ 2 * μ * T_Ωc := by
      rw [hT_eq]; ring
    have hwo_mul := mul_le_mul_of_nonneg_left hwo_ϕ_S₁ (show 0 ≤ δ' + δ * |R ^ 2 * μ| by positivity)
    have h4 : -R ^ 2 * μ * T_Ic + δ * |R ^ 2 * μ| * T_Ic + m * weightedOccupation ϕ f ≤
        (δ' + δ * |R ^ 2 * μ|) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
          |R ^ 2 * μ| * T_Ωc := by
      have hexp_wo : (δ' + δ * |R ^ 2 * μ|) * weightedOccupation ϕ f =
          δ' * weightedOccupation ϕ f + δ * |R ^ 2 * μ| * weightedOccupation ϕ f := by ring
      linarith only [h_first, h1, h2, h3, hwo_mul, hexp_wo]
    have h5 := mul_le_mul_of_nonneg_left hΩc_le (abs_nonneg (R ^ 2 * μ))
    have hexp_5 :
        (δ' + δ * |R ^ 2 * μ|) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
          |R ^ 2 * μ| *
            ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
              ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
                13 / (τ₀ * (N_read : ℝ))) * (M_occ * s₁ ^ 3 * cubeWeight D J f S₁)) =
        |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2) * weightedKinetic .d3 R ϕ f +
          (δ' + δ * |R ^ 2 * μ| +
            |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) +
              13 / (τ₀ * (N_read : ℝ)))) *
            (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) := by ring
    linarith only [h4, h5, hexp_5]
  -- Bound the total kinetic, `S₁`, and `S₂` error coefficients via `prop_4_6_coeff_bounds`
  have hk_ϕ_nn := weightedKinetic_nonneg (d := .d3) R ϕ f
  have hN_pos : (0 : ℝ) < (N_read : ℝ) := by exact_mod_cast (by omega : 0 < N_read)
  obtain ⟨hkin_total, hS₁_total, hS₂_total⟩ :=
    prop_4_6_coeff_bounds (C_red := C_red) hC₁ hC₃ hC₄₄ hM_occ rfl hRWs_one
      (Nat.cast_nonneg l) hN_pos hs₁_pos hδ hδ1 hδ' hδ'1 hτ₀
      hA hC_II hCφ hCψ hcw_S₁_nn hcw_S₂_nn hR hkin_abs hsmall
      ⟨div_nonneg zero_le_one (Nat.cast_nonneg l), div_nonneg (Nat.cast_nonneg l) hq_pos.le⟩
  have hkin_drop := mul_le_mul_of_nonneg_right hkin_total hk_ϕ_nn
  have h1mk_nn0 : 0 ≤ 1 - δ / 2 := by linarith only [hδ1]
  have h23_scaled := mul_le_mul_of_nonneg_left h23_qbar h1mk_nn0
  have h23_dist :
      (1 - δ / 2) *
        ((1 + C₃ * (1 + C_II) * δ' +
          (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) * weightedKinetic .d3 R ϕ f +
        (C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁) +
        ((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂) =
      ((1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2)) *
        weightedKinetic .d3 R ϕ f +
      (1 - δ / 2) *
        ((C₃ * (1 + C_II) * δ' +
          (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2)) *
          (M_occ * s₁ ^ 3 * cubeWeight D J f S₁)) +
      (1 - δ / 2) * (((3 / 2) * C_φ * M_occ) * s₁ * cubeWeight D J f S₂) := by ring
  rw [h23_dist] at h23_scaled
  have hkin_sum :
      ((1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2)) *
        weightedKinetic .d3 R ϕ f +
      |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2) * weightedKinetic .d3 R ϕ f =
      ((1 - δ / 2) *
        (1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
        |R ^ 2 * μ| * ((C₄₄ / τ₀) * ((l : ℝ) / R) ^ 2)) *
        weightedKinetic .d3 R ϕ f := by ring
  dsimp only [s₁, S₁] at h1_mean h2_kin hstep4_lm h23_scaled hchem_diff hkin_drop hkin_sum hS₁_total hS₂_total ⊢
  linarith only [h1_mean, h2_kin, hstep4_lm, h23_scaled, hchem_diff, hkin_drop, hkin_sum, hS₁_total, hS₂_total]

open Classical in
/-- Proposition 4.6 in the thermodynamic limit. For each `ξ > 0`, the torus cut
is bounded by `ξ * vol .d3 R Finset.univ * nsq f` for all sufficiently large
periods `L`, uniformly over the mesh. -/
theorem proposition_4_6 :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ (q l N_read : ℕ) [NeZero N_read] (W : Window)
        {J b R m μ δ δ' τ₀ A C_II C_φ C_ψ ξ : ℝ},
        1 / 2 ≤ W.α →
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q →
        (loopLen 3 (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → R = polaronR .d3 (4 / J) → (W.s : ℝ) ≤ R →
        0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ₀ →
        Reading.readBondConst .d3 δ' τ₀ ≤ (1 + 1 / δ') * 32 * (N_read : ℝ) ^ 2 → 0 < ξ →
        0 ≤ A → 0 ≤ C_II → 0 ≤ C_φ → 0 ≤ C_ψ →
        |m - R ^ 2 * μ| ≤ δ' →
        (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' +
            (C_red / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
          |R ^ 2 * μ| * (C_red / τ₀) * ((l : ℝ) / R) ^ 2 ≤ 1 - δ' →
        τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) +
          (1 + C_II) * δ' +
          ((1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (1 + C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) ≤ δ →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh] (D : Grid .d3 L q) {u : Sites .d3 L → Kind},
          SpinLabelOneBodyFixedShift L l W R δ' C_II (loopLen 3 (2 * l) : ℝ) ((C_φ + C_ψ) / (q : ℝ)) →
          ∀ (π : Law (Region .d3 L))
            (ψ ψt : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
          (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
          (∀ x, ψt x ≠ 0 → extProfile π x = 1) →
          ∀ (S₂ : Finset (Sites .d3 L)), S₂ ⊆ corners .d3 L q →
          (∀ I, 0 < π.weight I →
            (∀ x ∈ rim .d3 I ∪ rim .d3 Iᶜ, siteCorner q x ∈ S₂) ∧
            (∀ z ∈ S₂, ∀ j, ((planes .d3 I (cube q z) j).card : ℝ) ≤ A)) →
          (∀ x, x ∉ S₂.biUnion (cube q) →
            (∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
              extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x) ∧
            (∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
              extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
              extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |extProfile π y - extProfile π x| ≤ C_φ / (q : ℝ)) →
          (∀ x ∈ S₂.biUnion (cube q),
            |∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d3.toNat L).Adj x y),
              (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
            |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
              extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
              2 * extProfile π z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |ψ y - ψ x| ≤ C_ψ / (q : ℝ) ∧ |ψt y - ψt x| ≤ C_ψ / (q : ℝ)) →
          ∀ {f : Wave .d3 L},
          (∀ η, f η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
          π.mean (fun I =>
            labelMean .d3 L l τ₀ (unifSiteLaw .d3 L) (nonVoidZone .d3 L q u) f
              (fun v s ω =>
                (1 - δ) *
                  (scalePair
                    (truncPair .d3 L l v
                      (lowExchangeRegion .d3 L l τ₀ v (nonVoidZone .d3 L q u) s)
                      (readWave .d3 L l τ₀ v (nonVoidZone .d3 L q u) s f) ω)
                    ψ hψ).excess W R μ Iᶜ +
                (δ / 4) *
                  (scalePair
                    (truncPair .d3 L l v
                      (lowExchangeRegion .d3 L l τ₀ v (nonVoidZone .d3 L q u) s)
                      (readWave .d3 L l τ₀ v (nonVoidZone .d3 L q u) s f) ω)
                    ψ hψ).q W R Iᶜ)) +
            weightedKinetic .d3 R ψt f - m * weightedOccupation ψt f -
            C_red * (1 + |R ^ 2 * μ|) * δ * ((q : ℝ) / R) ^ 3 *
              cubeWeight D J f (extNonVoidCubes .d3 L q π u) -
            C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * ((l : ℝ) / R) * ((q : ℝ) / R)) *
              ((q : ℝ) / R) * cubeWeight D J f S₂ -
            ξ * vol .d3 R (Finset.univ : Region .d3 L) * nsq f ≤
          π.mean (fun I => exteriorGrand .d3 R m Iᶜ f) := by
  obtain ⟨C_red, hC_red, hfin⟩ := Flex.proposition_4_6_finite
  refine ⟨C_red, hC_red, ?_⟩
  intro q l N_read _ W J b R m μ δ δ' τ₀ A C_II C_φ C_ψ ξ
    hα hN hl h2lq hloop_q hJ hR_eq hWsR hδ hδ1 hδ' hδ'1 hτ₀ hbond hξ hA hC_II hCφ hCψ
    hm_slope hkin_abs hsmall
  let L₀ : ℕ := max (max q (20 * (2 * l + 2))) (Nat.ceil (12 / ξ))
  filter_upwards [Filter.eventually_ge_atTop L₀] with L hLL₀
  intro _ _ D u hII π ψ ψt hψ hpart hsupp_ψt S₂ hS₂ hsurf_I hloc_S₂ hφ_lip hφ_lap hφ_d2 hψ_lip
    f hfits
  have hqL : q ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLL₀
  have h20L : 20 * (2 * l + 2) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLL₀
  have hceilL : Nat.ceil (12 / ξ) ≤ L := (le_max_right _ _).trans hLL₀
  have h12_le : 12 ≤ ξ * (L : ℝ) := by
    have h1 : 12 / ξ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilL)
    rw [mul_comm]
    exact (div_le_iff₀ hξ).mp h1
  have hR : 0 < R := hR_eq ▸ polaronR_pos .d3 (show 0 < 4 / J by positivity)
  have hvol_eq : vol .d3 R (Finset.univ : Region .d3 L) = (L : ℝ) ^ 3 / R ^ 3 := by
    unfold vol
    rw [Finset.card_univ, Phys.card_site]
    simp [Dim.toNat]
  have hcut_le : (12 * (L : ℝ) ^ 2 / R ^ 3) * nsq f ≤
      ξ * vol .d3 R (Finset.univ : Region .d3 L) * nsq f := by
    rw [hvol_eq]
    refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f)
    have hm := mul_le_mul_of_nonneg_right h12_le (show 0 ≤ (L : ℝ) ^ 2 / R ^ 3 by positivity)
    linarith only [hm, show 12 * ((L : ℝ) ^ 2 / R ^ 3) = 12 * (L : ℝ) ^ 2 / R ^ 3 by ring,
      show (ξ * (L : ℝ)) * ((L : ℝ) ^ 2 / R ^ 3) = ξ * ((L : ℝ) ^ 3 / R ^ 3) by ring]
  have hmain := hfin L q l N_read D W hα hN hl h2lq hqL h20L hloop_q hJ hR_eq hWsR
    hδ hδ1 hδ' hδ'1 hτ₀ hbond hA hC_II hCφ hCψ hII hm_slope hkin_abs hsmall
    π ψ ψt hψ hpart hsupp_ψt S₂ hS₂ hsurf_I hloc_S₂ hφ_lip hφ_lap hφ_d2 hψ_lip hfits
  exact (sub_le_sub le_rfl hcut_le).trans hmain

end WeakExchange.Flex
