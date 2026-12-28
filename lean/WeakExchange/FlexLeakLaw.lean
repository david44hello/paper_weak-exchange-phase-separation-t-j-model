-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the OutsideCells label integrals and leakage bounds to the smooth rectangular law.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLaw
public import WeakExchange.FlexLeak
import Mathlib

/-! # Section 4 leakage after averaging the coherent spin labels -/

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
open scoped Classical

section
variable [Mesh] {d : Dim} {L l q : ℕ} [NeZero L] {τ J b : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

lemma parts_diam (hl : 1 ≤ l) (hL : l ≤ L) (v : Sites d L) :
    ∀ D ∈ parts d L l v, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l := by
  intro D hD x hx y hy
  obtain ⟨z,rfl⟩ := (mem_parts v).mp hD
  exact (Wall.near_iff_torusMaxDist_le _ x y).mp (near_of_same_cell l hl hL v x y
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))

lemma parts_keep_nonVoidZone (D : Grid d L q)
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    (v : Sites d L) :
    Reading.KeepsLow f (lowExchangeRegion d L l τ v (nonVoidZone d L q u)) := by
  intro s x hn hx
  refine Finset.mem_inter.mpr ⟨hx,?_⟩
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : η x = none
  · have he : f η = 0 := by
      by_contra hne
      exact h (Outside.hole_mem_nonVoidZone D (hfits η hne) (x := x) (by simp [holes,hη])).2
    simp [he]
  · simp [hη]

/-- Exact scaled trace for one fixed exchange branch. -/
lemma integral_scaled_trace_at (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ϕ : Sites d L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (B : Region d L) :
    (∫ ω, spinLabelWeight d L l v φ ω * (scalePair (rawPair d L l v φ ω) ϕ hϕ).localTrace B
       ∂allMeasure (Sites d L) (Sites d L)) =
      ∑ x ∈ B, ϕ x ^ 2 * Exclusion.siteWt φ x := by
  have htr : ∀ ω, spinLabelWeight d L l v φ ω *
      (scalePair (rawPair d L l v φ ω) ϕ hϕ).localTrace B =
      ∑ X : Finset (Sites d L),
        (∑ x ∈ X, if x ∈ B then ϕ x ^ 2 else 0) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
    intro ω
    have hloc : (scalePair (rawPair d L l v φ ω) ϕ hϕ).localTrace B =
        ∑ x : Sites d L, (if x ∈ B then ϕ x ^ 2 else 0) *
          ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re := by
      rw [scalePair_localTrace]
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hloc, spinLabelWeight_mul_rawPair_trace]
  rw [integral_congr_ae (Filter.Eventually.of_forall htr),
    (integral_labelAmp_holes_expect (l := l) v φ
      (fun X => ∑ x ∈ X, if x ∈ B then ϕ x ^ 2 else 0)).2]
  have hocc_B : (∑ η, (∑ x ∈ holes η, if x ∈ B then ϕ x ^ 2 else 0) * ‖φ η‖ ^ 2) =
      ∑ x : Sites d L, (if x ∈ B then ϕ x ^ 2 else 0) * siteOccupation x φ := by
    unfold siteOccupation
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun x _ => rfl
    ext x; simp
  rw [hocc_B]
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

lemma integral_trace_at (v : Sites d L) (φ : TJConf (Sites d L) → ℂ) (B : Region d L) :
    (∫ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B
       ∂allMeasure (Sites d L) (Sites d L)) = occupation d B φ := by
  have htr : ∀ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B =
      ∑ X : Finset (Sites d L), ((X ∩ B).card : ℝ) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
    intro ω
    have he : (rawPair d L l v φ ω).localTrace B =
        ∑ x : Sites d L, (if x ∈ B then (1 : ℝ) else 0) *
          ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re := by
      unfold Pair.localTrace
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [he, spinLabelWeight_mul_rawPair_trace]
    refine Finset.sum_congr rfl fun X _ => ?_
    congr 1
    simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (integral_congr_ae (Filter.Eventually.of_forall htr)).trans
    (integral_labelAmp_holes_expect (l := l) v φ (fun X => ((X ∩ B).card : ℝ))).2

lemma integral_read_trace (v : Sites d L) (Z : Region d L) (s : Outcome d L l τ v)
    (f : Wave d L) (B : Region d L) :
    (∫ ω, spinLabelWeight d L l v (readWave d L l τ v Z s f) ω *
      (rawPair d L l v (readWave d L l τ v Z s f) ω).localTrace B
      ∂allMeasure (Sites d L) (Sites d L)) =
      occupation d B (Reading.readWave d τ (parts d L l v) s f) :=
  (integral_trace_at (l := l) v _ B).trans (Reading.occupation_readWave_cplx s f B)

end

/-- A low window cut by Z loses no extra local weight when A is contained in Z. -/
theorem local_outside_lowExchange_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L l N_read : ℕ) [NeZero L] [NeZero N_read]
      {τ₀ R r : ℝ}, 2 ≤ N_read → 1 ≤ l → 20 * (2*l+2) ≤ L →
      0 < τ₀ → 0 < R → (loopLen d.toNat (2*l) : ℝ) ≤ r →
      ∀ (v : Sites d L) (Z A : Region d L), A ⊆ Z → ∀ f : Wave d L,
      (∑ s : Outcome d L l τ₀ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Z s f) ω *
          (rawPair d L l v (readWave d L l τ₀ v Z s f) ω).localTrace
            (A \ lowExchangeRegion d L l τ₀ v Z s)
          ∂allMeasure (Sites d L) (Sites d L)) ≤
        C / τ₀ * ((l:ℝ)/R)^2 * (R^2 * kinetic d (thicken d r A) f) +
          13 / (τ₀ * (N_read:ℝ)) * occupation d A f := by
  obtain ⟨C,hC,h⟩ := Reading.local_leakage d
  refine ⟨C,hC,?_⟩
  intro _ L l N _ _ τ₀ R r _ hl hL ht hR hr v Z A ha f
  have hlL : l ≤ L := by omega
  have he (s : Outcome d L l τ₀ v) :
      A \ lowExchangeRegion d L l τ₀ v Z s = A \ Reading.lowExchangeRegion (parts d L l v) s := by
    ext x
    by_cases hx : x ∈ A
    · simp [lowExchangeRegion,hx,ha hx]
    · simp [hx]
  simp_rw [integral_read_trace, he]
  refine le_add_of_le_of_nonneg ((h ht hl hL hr (parts_disjoint v)
    (Finset.eq_univ_of_forall (parts_cover v)) (parts_card hl hlL v)
    (parts_diam hl hlL v) A f).trans_eq ?_) (mul_nonneg (by positivity) (Crude.occupation_nonneg ..))
  field_simp

/-- Local loss in an arbitrary test region, including regions crossing the edge of Z. -/
theorem local_outside_nonVoidZone_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L q l : ℕ) [NeZero L] (D : Grid d L q)
      {J b τ₀ R r : ℝ} {u : Sites d L → Kind},
      1 ≤ l → 20 * (2*l+2) ≤ L → 0 < τ₀ → 0 < R → (loopLen d.toNat (2*l) : ℝ) ≤ r →
      ∀ (v : Sites d L) (A : Region d L) {f : Wave d L},
      (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) →
      let Z := nonVoidZone d L q u
      (∑ s : Outcome d L l τ₀ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Z s f) ω *
          (rawPair d L l v (readWave d L l τ₀ v Z s f) ω).localTrace
            (A \ lowExchangeRegion d L l τ₀ v Z s)
          ∂allMeasure (Sites d L) (Sites d L)) ≤
        C / τ₀ * ((l:ℝ)/R)^2 * (R^2 * kinetic d (thicken d r A) f) := by
  obtain ⟨C,hC,h⟩ := Reading.local_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro _ L q l _ D J b τ₀ R r u hl hL ht hR hr v A f hfits Z
  have hlL : l ≤ L := by omega
  simp_rw [integral_read_trace]
  exact (h ht hl hL hr (parts_disjoint v) (parts_card hl hlL v) (parts_diam hl hlL v)
    A f (fun x _ _ => parts_cover v x) _ (parts_keep_nonVoidZone D hfits v)).trans_eq (by field_simp)

/-- The numerical phase allowance is kept here solely for the existing Section 4
coefficient estimates. The smooth spectral inequality itself has zero such error. -/
theorem weighted_outside_nonVoidZone_le (d : Dim) :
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
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f := by
  obtain ⟨C,hC,h⟩ := Reading.weighted_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro _ L q l N _ _ D J b τ₀ R r lip u _ hl _ _ hL ht hR hlip0 hr v A ϕ hϕ hsupp hlip f hfits
  have hlL : l ≤ L := by omega
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (weightedOccupation_nonneg ..))
  have hmain := h ht hl hL hr hR hlip0 (parts_disjoint v) (parts_card hl hlL v)
    (parts_diam hl hlL v) A ϕ f hsupp hlip (fun x _ _ => parts_cover v x)
    _ (parts_keep_nonVoidZone D hfits v)
  refine le_trans (le_of_eq ?_) hmain
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_scaled_trace_at]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (ϕ x ^ 2 * ·) (Reading.siteWt_readWave_cplx s f x)

end WeakExchange.Flex
