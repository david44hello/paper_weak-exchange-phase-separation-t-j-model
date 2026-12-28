-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.OutsideSurface to smooth readings on rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRaw
public import WeakExchange.Outside
public import WeakExchange.LabelTrace
import Mathlib

/-! # Local charge comparison for the measured pairs -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open WeakExchange.Outside
open scoped BigOperators Matrix ComplexOrder

variable [Mesh] {d : Dim} {L l : ℕ} [NeZero L]

lemma rawPair_localTrace_split (v : Sites d L) (Ω B : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).localTrace B =
      (truncPair d L l v Ω φ ω).localTrace B + (rawPair d L l v φ ω).localTrace (B \ Ω) := by
  let p := rawPair d L l v φ ω
  change p.localTrace B = (p.restrictSupport Ω).localTrace B + p.localTrace (B \ Ω)
  rw [p.restrictSupport_localTrace, p.localTrace_add_sdiff]

/-- **Section 4.3 Pointwise Cell-Type Transfer Inequality:**
`1(K bad there)(1 + Tr_{B_K} Γ_σ) ≤ 1(K bad here at η/2)(1 + Tr_{B_K} Γ) + C_{η,w} Tr_{B_K \ Ω_σ} Γ_σ`. -/
theorem untruncBad_indicator_le {R w η : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (hwR : 1 ≤ w * R)
    (hη : 0 < η) (K : Cells d L R w) (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) (c : Sites d L) :
    open Classical in
    let p_raw := rawPair d L l v φ ω
    let p := truncPair d L l v Ω φ ω
    (if untruncBad R η Ω p_raw (K.large c) then 1 + p_raw.localTrace (K.large c) else 0) ≤
      (if p.bad R (η / 2) (K.large c) then 1 + p.localTrace (K.large c) else 0) +
        cellBadConst d w η * p_raw.localTrace (K.large c \ Ω) := by
  open Classical in
  intro p_raw p
  let B := K.large c
  let t := p_raw.localTrace (B \ Ω)
  have ht_nn : 0 ≤ t :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
  have hp_nn : 0 ≤ p.localTrace B :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hsplit : p_raw.localTrace B = p.localTrace B + t :=
    rawPair_localTrace_split (l := l) v Ω B φ ω
  have hC1 : 1 ≤ cellBadConst d w η := one_le_cellBadConst d hw hη
  change (if untruncBad R η Ω p_raw B then 1 + p_raw.localTrace B else 0) ≤
    (if p.bad R (η / 2) B then 1 + p.localTrace B else 0) + cellBadConst d w η * t
  by_cases hbad_raw : untruncBad R η Ω p_raw B
  · simp only [hbad_raw, ↓reduceIte]
    by_cases hbad_tr : p.bad R (η / 2) B
    · simp only [hbad_tr, ↓reduceIte, hsplit]
      have ht_le : t ≤ cellBadConst d w η * t := le_mul_of_one_le_left ht_nn hC1
      linarith only [ht_le]
    · simp only [hbad_tr, ↓reduceIte, zero_add]
      have hor : p.full R (η / 2) B ∨ p.empty R (η / 2) B := by
        unfold Pair.bad at hbad_tr; tauto
      rcases hor with hfull | hemp
      · obtain ⟨hvol_sdiff, χ, hχ_unit, hbloch, htn⟩ := hfull
        have hM_tr : p.localTrace B ≤ rhoStarConst d * (41 * w) ^ d.toNat + η / 2 := by
          let M : Kernel d L := Pair.block (d := d) B (p.Γ - Pair.ballKernel d L R χ)
          have hdiag : p.localTrace B - (rhoStarConst d / R ^ d.toNat) * (B.card : ℝ) =
              ∑ α : Orb d L, (1 : ℝ) * (M α α).re := by
            rw [Fintype.sum_prod_type]
            simp only [one_mul]
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · have hsum_B : ∑ x ∈ B, ∑ i : Fin 2, (M (x, i) (x, i)).re =
                  p.localTrace B - ∑ x ∈ B, (rhoStarConst d / R ^ d.toNat) := by
                unfold Pair.localTrace
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun x hxB => ?_
                have hMx : ∀ i : Fin 2, (M (x, i) (x, i)).re =
                    (p.Γ (x, i) (x, i)).re - ((Pair.ballKernel d L R χ) (x, i) (x, i)).re := by
                  intro i; simp [M, Pair.block, hxB]
                simp_rw [hMx, Finset.sum_sub_distrib, ballKernel_site_diag_re hR hχ_unit x]
              rw [hsum_B, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · intro x _ hxB
              refine Finset.sum_eq_zero fun i _ => ?_
              dsimp only [M]
              simp [Pair.block, hxB]
          have habs := (abs_le.mp (abs_weighted_diag_le_matTraceNorm M (fun _ => 1)
            (fun _ => by norm_num))).2
          rw [← hdiag] at habs
          have hvol := mul_le_mul_of_nonneg_left (cells_large_vol_le hR hwR K c)
            (Sec1.rhoStarConst_pos d).le
          have hrew : (rhoStarConst d / R ^ d.toNat) * (B.card : ℝ) =
              rhoStarConst d * ((B.card : ℝ) / R ^ d.toNat) := by ring
          dsimp only [B] at hrew
          linarith only [habs, htn, hvol, hrew]
        -- Show `t > t₀` because `¬ untruncFull R η Ω p_raw B`
        let M_w := rhoStarConst d * (41 * w) ^ d.toNat + η / 2
        let t₀ := min (η / 4) ((η / 4) ^ 2 / (4 * (M_w + η / 4)))
        have hM_pos : 0 < M_w := by
          have := Sec1.rhoStarConst_pos d; dsimp only [M_w]; positivity
        have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
        have htn_gt : η < Holes.matTraceNorm (Pair.block (d := d) B
            (p_raw.Γ - Pair.ballKernel d L R χ)) := by
          by_contra hle
          push Not at hle
          refine hbad_raw.1 ⟨?_, χ, hχ_unit, ?_, hle⟩
          · have hpΩ : p.Ω = Ω := truncPair_Ω (l := l) v Ω φ ω
            rw [← hpΩ]; linarith only [hvol_sdiff, hη]
          · have hpχ : p.χ = p_raw.χ := rfl
            rw [← hpχ]; linarith only [hbloch, hη]
        have hblock_add : Pair.block (d := d) B (p_raw.Γ - Pair.ballKernel d L R χ) =
            Pair.block (d := d) B (p_raw.Γ - p.Γ) +
              Pair.block (d := d) B (p.Γ - Pair.ballKernel d L R χ) := by
          ext i j
          simp only [Pair.block, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
          split_ifs <;> ring
        have htn_tri : Holes.matTraceNorm (Pair.block (d := d) B
            (p_raw.Γ - Pair.ballKernel d L R χ)) ≤
            2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t + t + η / 2 := by
          rw [hblock_add]
          exact (Holes.matTraceNorm_add_le _ _).trans
            (add_le_add (p_raw.matTraceNorm_sub_restrictSupport_le Ω B) htn)
        have ht_gt : t₀ < t := by
          by_contra htle
          push Not at htle
          have ht_q : t ≤ η / 4 := htle.trans (min_le_left _ _)
          have ht_sq : t ≤ (η / 4) ^ 2 / (4 * (M_w + η / 4)) := htle.trans (min_le_right _ _)
          have hraw_le : p_raw.localTrace B ≤ M_w + η / 4 := by
            dsimp only [M_w]; linarith only [hsplit, hM_tr, ht_q]
          have hprod_le : 4 * (p_raw.localTrace B * t) ≤ (η / 4) ^ 2 := by
            have h1 : p_raw.localTrace B * t ≤ (M_w + η / 4) * t :=
              mul_le_mul_of_nonneg_right hraw_le ht_nn
            have h2 : 4 * ((M_w + η / 4) * t) ≤ (η / 4) ^ 2 := by
              have hden : 0 < 4 * (M_w + η / 4) := by positivity
              have hm := (le_div_iff₀ hden).mp ht_sq
              linarith
            linarith
          have hsqrt_le : 2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t ≤ η / 4 := by
            have hraw_nn : 0 ≤ p_raw.localTrace B := by linarith only [hsplit, hp_nn, ht_nn]
            have hsq_eq : (2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt t) ^ 2 =
                4 * (p_raw.localTrace B * t) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hraw_nn, Real.sq_sqrt ht_nn]; ring
            nlinarith [Real.sqrt_nonneg (p_raw.localTrace B), Real.sqrt_nonneg t]
          linarith only [htn_gt, htn_tri, hsqrt_le, ht_q]
        have h1 : 1 + p_raw.localTrace B ≤ ((1 + M_w) / t₀ + 1) * t := by
          have hmul : 1 + M_w ≤ ((1 + M_w) / t₀) * t := by
            rw [div_mul_eq_mul_div, le_div_iff₀ ht₀_pos]
            exact mul_le_mul_of_nonneg_left ht_gt.le (by positivity)
          dsimp only [M_w] at hmul ⊢
          linarith only [hsplit, hM_tr, hmul]
        have hC_ge : (1 + M_w) / t₀ + 1 ≤ cellBadConst d w η := le_max_right _ _
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge ht_nn)
      · -- `p.empty R (η / 2) B` holds while `¬ untruncEmpty R η Ω p_raw B`
        have ht_gt : η / 2 < t := by
          by_contra htle
          push Not at htle
          refine hbad_raw.2 ⟨?_, ?_⟩
          · have hpΩ : p.Ω = Ω := truncPair_Ω (l := l) v Ω φ ω
            rw [← hpΩ]; linarith only [hemp.1, hη]
          · linarith only [hsplit, hemp.2, htle]
        have h1 : 1 + p_raw.localTrace B ≤ (2 / η + 2) * t := by
          have hmul : 1 + η / 2 ≤ (2 / η + 1) * t := by
            have heq : (2 / η + 1) * (η / 2) = 1 + η / 2 := by field_simp [hη.ne']
            rw [← heq]
            exact mul_le_mul_of_nonneg_left ht_gt.le (by positivity)
          linarith only [hsplit, hemp.2, hmul]
        have hC_ge : 2 / η + 2 ≤ cellBadConst d w η := le_max_left _ _
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge ht_nn)
  · simp only [hbad_raw, ↓reduceIte]
    have hC_nn : 0 ≤ cellBadConst d w η := zero_le_one.trans hC1
    split_ifs
    · positivity
    · rw [zero_add]; exact mul_nonneg hC_nn ht_nn

/-- Summing `untruncBad_indicator_le` over `c ∈ K.inside Y` bounds `untruncBadCharge` by
`K.badCharge (η / 2)` plus `360^d * C_{η,w}` times the hole trace outside `Ω` on
`thicken d (21 * w * R) Y`. -/
theorem untruncBadCharge_pointwise_le {R w η : ℝ} (hR : 0 < R) (hw : 0 < w) (hwR : 1 ≤ w * R)
    (hη : 0 < η) (K : Cells d L R w) (v : Sites d L) (Ω Y : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    let p_raw := rawPair d L l v φ ω
    let p := truncPair d L l v Ω φ ω
    untruncBadCharge K η Ω p_raw Y ≤
      K.badCharge (η / 2) p Y +
        (360 : ℝ) ^ d.toNat * cellBadConst d w η *
          p_raw.localTrace (thicken d (21 * w * R) Y \ Ω) := by
  open Classical in
  intro p_raw p
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ K.inside Y) =>
    untruncBad_indicator_le (l := l) hR hw.le hwR hη K v Ω φ ω c
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hoverlap : ∑ c ∈ K.inside Y, p_raw.localTrace (K.large c \ Ω) ≤
      (360 : ℝ) ^ d.toNat * p_raw.localTrace (thicken d (21 * w * R) Y \ Ω) := by
    let ρ : Sites d L → ℝ := fun x =>
      if x ∉ Ω then ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re else 0
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => by
      by_cases hx : x ∈ Ω
      · simp [ρ, hx]
      · simp only [ρ, hx, not_false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ =>
          (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
    have htr_eq : ∀ Z : Region d L, p_raw.localTrace (Z \ Ω) = ∑ x ∈ Z, ρ x := by
      intro Z
      unfold Pair.localTrace
      dsimp only [ρ]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [Finset.mem_sdiff]
    simp_rw [htr_eq]
    have hswap : ∑ c ∈ K.inside Y, ∑ x ∈ K.large c, ρ x =
        ∑ x ∈ thicken d (21 * w * R) Y,
          (((K.inside Y).filter fun c => x ∈ K.large c).card : ℝ) * ρ x := by
      have h1 : ∀ c ∈ K.inside Y, ∑ x ∈ K.large c, ρ x =
          ∑ x ∈ thicken d (21 * w * R) Y, if x ∈ K.large c then ρ x else 0 := by
        intro c hc
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨cells_large_subset_thicken hw hR K hc h, h⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hρ_nn x)
    have hsub : ((K.inside Y).filter fun c => x ∈ K.large c) ⊆
        (K.origins.filter fun c => x ∈ K.large c) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact (show (((K.inside Y).filter fun c => x ∈ K.large c).card : ℝ) ≤
      ((K.origins.filter fun c => x ∈ K.large c).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans
      (cells_large_overlap_card_le hw hR hwR K x)
  have hC_nn : 0 ≤ cellBadConst d w η := zero_le_one.trans (one_le_cellBadConst d hw.le hη)
  have hmul := mul_le_mul_of_nonneg_left hoverlap hC_nn
  change untruncBadCharge K η Ω p_raw Y ≤
    K.badCharge (η / 2) p Y + cellBadConst d w η * ∑ c ∈ K.inside Y, p_raw.localTrace (K.large c \ Ω) at hsum
  linarith only [hsum, hmul, show cellBadConst d w η *
      ((360 : ℝ) ^ d.toNat * p_raw.localTrace (thicken d (21 * w * R) Y \ Ω)) =
    (360 : ℝ) ^ d.toNat * cellBadConst d w η *
      p_raw.localTrace (thicken d (21 * w * R) Y \ Ω) by ring]

end WeakExchange.Flex
