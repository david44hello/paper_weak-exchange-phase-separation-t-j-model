-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted Step 3 of Outside to smooth windows and translated rectangular partitions.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexStepThreeCut
public import WeakExchange.FlexLeakLaw
public import WeakExchange.FlexMeanLaw
public import WeakExchange.FlexMoments
public import WeakExchange.FlexFixed
public import WeakExchange.FlexReadKinetic
import Mathlib

/-! # Reduction of the measured kinetic comparison on a rectangular mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

section Complexification
variable {d : Dim} {L : ℕ} [NeZero L]

lemma weightedKinetic_ofReal (R : ℝ) (ϕ : Sites d L → ℝ) (f : Wave d L) :
    weightedKinetic d R ϕ (fun η => (f η : ℂ)) = weightedKinetic d R ϕ f := by
  unfold weightedKinetic
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real]

lemma weightedOccupation_ofReal (ϕ : Sites d L → ℝ) (f : Wave d L) :
    weightedOccupation ϕ (fun η => (f η : ℂ)) = weightedOccupation ϕ f := by
  simp [weightedOccupation, siteOccupation, Complex.norm_real]

end Complexification

set_option maxHeartbeats 2000000 in
/-- Step 3 of the reduction. The constant works simultaneously for every mesh.
The number N_read enters only through the numerical bound for the reading cost. -/
theorem step3_truncPair_qbar_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid .d3 L q) (W : Window)
        {J b τ₀ R δ' C_II r L_ϕ : ℝ} {u : Sites .d3 L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 20 * (2 * l + 2) ≤ L →
        0 < τ₀ → Reading.readBondConst .d3 δ' τ₀ ≤ (1 + 1 / δ') * 32 * (N_read:ℝ)^2 →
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
          occupation .d3 (thicken .d3 r A) f := by
  obtain ⟨C_44, hC44, hout_44⟩ := weighted_outside_nonVoidZone_le .d3
  refine ⟨max 2500 (24 * C_44), by positivity, ?_⟩
  intro _ L q l N_read _ _ D W J b τ₀ R δ' C_II r L_ϕ u
    hnum hl h2lq hqL hL hτ₀ hN hR hδ' hδ'1 hC_II hLϕ hr hII
    A ϕ hϕ hsupp hlip f hfits
  let Y_zone := nonVoidZone .d3 L q u
  let C₃ := max 2500 (24 * C_44)
  have hlL : l ≤ L := by omega
  have h2lL : 2 * l ≤ L := by omega
  have h1_inv : 1 + 1 / δ' ≤ 2 / δ' := by
    have : 1 ≤ 1 / δ' := (one_le_div hδ').mpr hδ'1
    linarith [show 1 / δ' + 1 / δ' = 2 / δ' by ring]
  have hWs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
  -- Step 3c pointwise in `(v, s)`: integrate `qbar_scalePair_truncPair_le_rawPair` over `ω`
  have htrunc_v : ∀ v : Sites .d3 L,
      ∑ s : Outcome .d3 L l τ₀ v,
        (∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ
          ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      (1 + δ') *
        ((1 + C_II * δ') *
          (∑ s : Outcome .d3 L l τ₀ v,
            weightedKinetic .d3 R ϕ (readWave .d3 L l τ₀ v Y_zone s f)) +
        C_II * δ' * ((l : ℝ) *
          ∑ s : Outcome .d3 L l τ₀ v,
            weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l τ₀ v Y_zone s f)) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f) := by
    intro v
    have hper_s : ∀ s : Outcome .d3 L l τ₀ v,
        (∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
            (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ
          ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
        (1 + δ') *
          ((1 + C_II * δ') * weightedKinetic .d3 R ϕ (readWave .d3 L l τ₀ v Y_zone s f) +
            C_II * δ' * (l : ℝ) *
              weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l τ₀ v Y_zone s f) +
            C_II * δ' * occupation .d3 (thicken .d3 r A) (readWave .d3 L l τ₀ v Y_zone s f)) +
        12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
              (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) := by
      intro s
      let φ_s := readWave .d3 L l τ₀ v Y_zone s f
      let Ω_s := lowExchangeRegion .d3 L l τ₀ v Y_zone s
      have hi_tr := (integrable_spinLabelWeight_scalePair_truncPair (l := l)
        v Ω_s φ_s ϕ hϕ W R 0 Finset.univ).2.2.1
      have hi_raw := (integrable_spinLabelWeight_scalePair_rawPair (l := l)
        v φ_s ϕ hϕ W R 0 Finset.univ).2.2.1
      have hi_loc := (integrable_spinLabelWeight_scalePair_rawPair (l := l)
        v φ_s ϕ hϕ W R 0 Ω_sᶜ).1
      have hmono :
          (∫ ω, spinLabelWeight .d3 L l v φ_s ω *
            (scalePair (truncPair .d3 L l v Ω_s φ_s ω) ϕ hϕ).qbar W R Finset.univ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
          (1 + δ') *
            (∫ ω, spinLabelWeight .d3 L l v φ_s ω *
              (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).qbar W R Finset.univ
              ∂allMeasure (Sites .d3 L) (Sites .d3 L)) +
          12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (∫ ω, spinLabelWeight .d3 L l v φ_s ω *
              (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).localTrace Ω_sᶜ
              ∂allMeasure (Sites .d3 L) (Sites .d3 L)) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_raw.const_mul _) (hi_loc.const_mul _)]
        refine integral_mono hi_tr ((hi_raw.const_mul _).add (hi_loc.const_mul _)) fun ω => ?_
        have hq := mul_le_mul_of_nonneg_left
          (qbar_scalePair_truncPair_le_rawPair (l := l) W R hδ' v Ω_s φ_s ω ϕ hϕ)
          (spinLabelWeight_nonneg (l := l) v φ_s ω)
        linarith [show spinLabelWeight .d3 L l v φ_s ω *
            ((1 + δ') * (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).qbar W R Finset.univ +
              12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
                (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).localTrace Ω_sᶜ) =
          (1 + δ') * (spinLabelWeight .d3 L l v φ_s ω *
            (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).qbar W R Finset.univ) +
          12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (spinLabelWeight .d3 L l v φ_s ω *
              (scalePair (rawPair .d3 L l v φ_s ω) ϕ hϕ).localTrace Ω_sᶜ) by ring]
      exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left (hII v ϕ hϕ A hsupp hlip φ_s) (by positivity))
        le_rfl)
    have hsum_s := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hper_s s
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_s
    rw [sum_readWave_occupation (l := l) hτ₀ v Y_zone (thicken .d3 r A) f] at hsum_s
    have hout_v := hout_44 L q l N_read D hnum hl h2lq hqL hL hτ₀ hR hLϕ
      (by simpa [Dim.toNat] using hr) v A ϕ hϕ hsupp
      (by simpa [Dim.toNat] using hlip) hfits
    have hout_nn : 0 ≤ ∑ s : Outcome .d3 L l τ₀ v,
        ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
          (scalePair (rawPair .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).localTrace
            (lowExchangeRegion .d3 L l τ₀ v Y_zone s)ᶜ
          ∂allMeasure (Sites .d3 L) (Sites .d3 L) := by
      refine Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
        mul_nonneg (spinLabelWeight_nonneg (l := l) v _ ω) ?_
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((scalePair _ ϕ hϕ).positive.diag_nonneg (i := (x, i)))).1
    have h12 : 12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 ≤ (24 / δ') * (R / (W.s : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_inv (by norm_num : (0 : ℝ) ≤ 12))
        (sq_nonneg (R / (W.s : ℝ)))
      linarith [show 12 * (2 / δ') * (R / (W.s : ℝ)) ^ 2 = (24 / δ') * (R / (W.s : ℝ)) ^ 2 by ring]
    have hrem_le := mul_le_mul h12 hout_v hout_nn (by positivity)
    have hwall_assoc : C_II * δ' * (l : ℝ) *
        (∑ s : Outcome .d3 L l τ₀ v,
          weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l τ₀ v Y_zone s f)) =
        C_II * δ' * ((l : ℝ) *
          ∑ s : Outcome .d3 L l τ₀ v,
            weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l τ₀ v Y_zone s f)) := by ring
    linarith
  -- Bound `∑ s, weightedKinetic` for each `v` and take `(unifSiteLaw .d3 L).mean` over `v`
  unfold labelMean
  have hkin_s : ∀ v : Sites .d3 L,
      ∑ s : Outcome .d3 L l τ₀ v,
        weightedKinetic .d3 R ϕ (readWave .d3 L l τ₀ v Y_zone s f) ≤
      (1 + δ') * weightedKinetic .d3 R ϕ f +
        (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f := by
    intro v
    have hkin := sum_readWave_weightedKinetic_le hτ₀ hδ' hN
      (parts_disjoint v) hl (parts_card hl hlL v) R ϕ (fun η => (f η : ℂ))
    rw [weightedKinetic_ofReal, weightedOccupation_ofReal] at hkin
    refine hkin.trans (add_le_add le_rfl ?_)
    have hd3 : Dim.d3.toReal = 3 ∧ 2 * Dim.d3.toNat = 6 := ⟨rfl, rfl⟩
    rw [hd3.1, hd3.2]
    have hwo_nn : 0 ≤ weightedOccupation ϕ f :=
      Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
    have hfac : (1 + 1 / δ') * (64 * 3) ≤ 384 / δ' := by
      have := mul_le_mul_of_nonneg_right h1_inv (by norm_num : (0 : ℝ) ≤ 192)
      linarith [show (2 / δ') * 192 = 384 / δ' by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hwo_nn
  have hwall_m :
      (unifSiteLaw .d3 L).mean (fun v =>
        (l : ℝ) * ∑ s : Outcome .d3 L l τ₀ v,
          weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l τ₀ v Y_zone s f)) ≤
      (1 + δ') * weightedKinetic .d3 R ϕ f +
        (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f := by
    have hwall := mean_mul_l_sum_readWave_weightedWallKinetic_le hτ₀ hδ' hN
      (parts .d3 L l) parts_disjoint hl h2lL (parts_card hl hlL) R ϕ (fun η => (f η : ℂ))
    rw [weightedKinetic_ofReal, weightedOccupation_ofReal] at hwall
    refine hwall.trans
      (add_le_add le_rfl ?_)
    have hd3 : Dim.d3.toReal = 3 ∧ 2 * Dim.d3.toNat = 6 := ⟨rfl, rfl⟩
    rw [hd3.1, hd3.2]
    have hwo_nn : 0 ≤ weightedOccupation ϕ f :=
      Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
    have hfac : (1 + 1 / δ') * (64 * 3) ≤ 384 / δ' := by
      have := mul_le_mul_of_nonneg_right h1_inv (by norm_num : (0 : ℝ) ≤ 192)
      linarith [show (2 / δ') * 192 = 384 / δ' by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hwo_nn
  have hmean_step :
      (unifSiteLaw .d3 L).mean (fun v =>
        ∑ s : Outcome .d3 L l τ₀ v,
          ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ₀ v Y_zone s f) ω *
            (scalePair (truncPair .d3 L l v (lowExchangeRegion .d3 L l τ₀ v Y_zone s)
              (readWave .d3 L l τ₀ v Y_zone s f) ω) ϕ hϕ).qbar W R Finset.univ
            ∂allMeasure (Sites .d3 L) (Sites .d3 L)) ≤
      (1 + δ') *
        ((1 + C_II * δ') *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f) := by
    let g_mid : Sites .d3 L → ℝ := fun v =>
      (1 + δ') *
        ((1 + C_II * δ') *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' * ((l : ℝ) * ∑ s : Outcome .d3 L l τ₀ v,
          weightedWallKinetic .d3 l v R ϕ (readWave .d3 L l τ₀ v Y_zone s f)) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f)
    refine ((unifSiteLaw .d3 L).mean_le (g := g_mid) fun v _ => ?_).trans ?_
    · dsimp only [g_mid]
      exact (htrunc_v v).trans (add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hkin_s v) (by positivity)) le_rfl) le_rfl)
          (by positivity)) le_rfl)
    · dsimp only [g_mid]
      have hw_le :
          (1 + δ') * (C_II * δ' *
            (unifSiteLaw .d3 L).mean (fun i =>
              (l : ℝ) * ∑ s : Outcome .d3 L l τ₀ i,
                weightedWallKinetic .d3 l i R ϕ (readWave .d3 L l τ₀ i Y_zone s f))) ≤
          (1 + δ') * (C_II * δ' *
            ((1 + δ') * weightedKinetic .d3 R ϕ f +
              (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) *
                weightedOccupation ϕ f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwall_m (by positivity)) (by positivity)
      rw [(unifSiteLaw .d3 L).mean_add, (unifSiteLaw .d3 L).mean_const,
        (unifSiteLaw .d3 L).mean_scale, (unifSiteLaw .d3 L).mean_add,
        (unifSiteLaw .d3 L).mean_const, (unifSiteLaw .d3 L).mean_add,
        (unifSiteLaw .d3 L).mean_const, (unifSiteLaw .d3 L).mean_scale]
      linarith only [hw_le]
  -- Simplify constants under `C₃ = max 2500 (24 * C_44)` and `0 < δ' ≤ 1`
  have hC1 : (2500 : ℝ) ≤ C₃ := le_max_left _ _
  have hC2 : 24 * C_44 ≤ C₃ := le_max_right _ _
  have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ f
  have hwo_nn : 0 ≤ weightedOccupation ϕ f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
  have hocc_nn : 0 ≤ occupation .d3 (thicken .d3 r A) f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hcancel_R : (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2) =
      (24 * C_44 / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 := by
    field_simp [hR.ne', hWs_pos.ne', hδ'.ne', hτ₀.ne']
  have hc_kin :
      (1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) +
        (24 * C_44 / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 ≤
      1 + C₃ * (1 + C_II) * δ' + (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 := by
    have h1d_4 : (1 + δ') ^ 2 ≤ 4 := by nlinarith
    have hCδ : 0 ≤ C_II * δ' := mul_nonneg hC_II hδ'.le
    have h1 : (1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) ≤
        1 + 8 * (1 + C_II) * δ' := by
      have hid : (1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) =
          (1 + δ') ^ 2 + 2 * ((1 + δ') ^ 2 * (C_II * δ')) := by ring
      rw [hid]
      have h1d_3 : (1 + δ') ^ 2 ≤ 1 + 3 * δ' := by nlinarith
      have hm : (1 + δ') ^ 2 * (C_II * δ') ≤ 4 * (C_II * δ') :=
        mul_le_mul_of_nonneg_right h1d_4 hCδ
      linarith
    have h2 : 8 * (1 + C_II) * δ' ≤ C₃ * (1 + C_II) * δ' := by
      have h8 : (8 : ℝ) ≤ C₃ := by linarith [hC1]
      have hm := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (1 + C_II) * δ' by positivity)
      linarith
    have h3 : (24 * C_44 / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 ≤
        (C₃ / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hC2 (by positivity)) (sq_nonneg _)
    linarith
  have ha : (1 + δ') * C_II * δ' ≤ C₃ * (1 + C_II) * δ' := by
    have hCδ : 0 ≤ C_II * δ' := mul_nonneg hC_II hδ'.le
    have hstep1 : (1 + δ') * (C_II * δ') ≤ 2 * (C_II * δ') :=
      mul_le_mul_of_nonneg_right (by linarith) hCδ
    have hstep2 : 2 * ((1 + C_II) * δ') ≤ C₃ * ((1 + C_II) * δ') :=
      mul_le_mul_of_nonneg_right (by linarith [hC1]) (by positivity)
    linarith
  have hc_wo :
        (1 + δ') * (1 + 2 * C_II * δ') * (384 / δ') *
          (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ))) ≤
        (C₃ * (1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 := by
    have hb : (1 + δ') * (1 + 2 * C_II * δ') * (384 / δ') ≤ C₃ * (1 + C_II) / δ' := by
      have hnum : (1 + δ') * (1 + 2 * C_II * δ') * 384 ≤ C₃ * (1 + C_II) := by
        have hstep1 : 1 + 2 * C_II * δ' ≤ 2 * (1 + C_II) := by nlinarith
        have hstep2 : (1 + δ') * (1 + 2 * C_II * δ') ≤ 2 * (2 * (1 + C_II)) :=
          mul_le_mul (by linarith) hstep1 (by positivity) (by norm_num)
        have hstep3 : 1536 * (1 + C_II) ≤ C₃ * (1 + C_II) :=
          mul_le_mul_of_nonneg_right (by linarith [hC1]) (by positivity)
        linarith
      calc
        (1 + δ') * (1 + 2 * C_II * δ') * (384 / δ')
          = ((1 + δ') * (1 + 2 * C_II * δ') * 384) / δ' := by ring
        _ ≤ (C₃ * (1 + C_II)) / δ' := div_le_div_of_nonneg_right hnum hδ'.le
    have hc : (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ))) ≤
        (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 := by
      have h312 : (312 : ℝ) ≤ C₃ := by linarith
      calc
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ)))
          = (312 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 := by ring
        _ ≤ (C₃ / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h312 (by positivity)) (sq_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) hc
  have hc_lip :
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2) ≤
        (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2 := by
    calc
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2)
        = ((24 * C_44) / (δ' * τ₀)) * ((R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2) := by ring
      _ ≤ (C₃ / (δ' * τ₀)) * ((R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hC2 (by positivity)) (by positivity)
      _ = (C₃ / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 * (l : ℝ) ^ 4 * L_ϕ ^ 2 := by ring
  refine hmean_step.trans ?_
  have hexp_rhs :
      (1 + δ') *
        ((1 + C_II * δ') *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' *
          ((1 + δ') * weightedKinetic .d3 R ϕ f +
            (384 / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) * weightedOccupation ϕ f) +
        C_II * δ' * occupation .d3 (thicken .d3 r A) f) +
      (24 / δ') * (R / (W.s : ℝ)) ^ 2 *
        ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic .d3 R ϕ f +
          (C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation .d3 (thicken .d3 r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f) =
      ((1 + δ') * ((1 + C_II * δ') * (1 + δ') + C_II * δ' * (1 + δ')) +
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * ((l : ℝ) / R) ^ 2)) *
        weightedKinetic .d3 R ϕ f +
      ((1 + δ') * (1 + 2 * C_II * δ') * (384 / δ') *
          (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
        (24 / δ') * (R / (W.s : ℝ)) ^ 2 * (13 / (τ₀ * (N_read : ℝ)))) *
        weightedOccupation ϕ f +
      ((1 + δ') * C_II * δ' + (24 / δ') * (R / (W.s : ℝ)) ^ 2 * ((C_44 / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2)) *
        occupation .d3 (thicken .d3 r A) f := by ring
  rw [hexp_rhs, hcancel_R]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hc_kin hk_nn)
    (mul_le_mul_of_nonneg_right hc_wo hwo_nn))
    (mul_le_mul_of_nonneg_right (add_le_add ha hc_lip) hocc_nn)

end WeakExchange.Flex
