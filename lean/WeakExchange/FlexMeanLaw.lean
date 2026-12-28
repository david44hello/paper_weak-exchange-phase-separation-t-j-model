-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexLaw
public import WeakExchange.Outside
import Mathlib

/-! # Means and trace identities for complete smooth readings -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder
open WeakExchange.Outside
open Filter Topology

variable [Mesh]

variable {d : Dim} {L l : ℕ} [NeZero L] {τ : ℝ}

lemma sum_readWave_nsq (hτ : 0 < τ) (v : Sites d L) (Z : Region d L) (f : Wave d L) :
    ∑ s : Outcome d L l τ v, nsq (readWave d L l τ v Z s f) = nsq f := by
  unfold readWave
  rw [Reading.lemma_8_2_wave_nsq_eq d hτ (parts_disjoint v)]
  simp [nsq,Complex.norm_real]

lemma sum_readWave_occupation (hτ : 0 < τ) (v : Sites d L) (Z B : Region d L) (f : Wave d L) :
    ∑ s : Outcome d L l τ v, occupation d B (readWave d L l τ v Z s f) = occupation d B f := by
  unfold readWave
  rw [Reading.lemma_8_2_wave_occupation_eq d hτ (parts_disjoint v)]
  simp [occupation,Complex.norm_real]

lemma sum_readWave_weightedOccupation (hτ : 0 < τ) (v : Sites d L) (Z : Region d L)
    (u : Sites d L → ℝ) (f : Wave d L) :
    ∑ s : Outcome d L l τ v, weightedOccupation u (readWave d L l τ v Z s f) = weightedOccupation u f := by
  simp only [weightedOccupation_eq_blockCount,readWave]
  rw [Reading.lemma_8_2_wave_hole_weight_eq d hτ (parts_disjoint v)]
  simp [Complex.norm_real]
lemma labelMean_scale (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (c : ℝ)
    (Φ : Observable d L l τ) :
    labelMean d L l τ v_law Y_zone f (fun v s ω => c * Φ v s ω) =
      c * labelMean d L l τ v_law Y_zone f Φ := by
  unfold labelMean
  rw [← v_law.mean_scale]
  congr 1; funext v
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)

lemma labelMean_add (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ₁ Φ₂ : Observable d L l τ)
    (h₁ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₁ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (h₂ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₂ v s ω)
      (allMeasure (Sites d L) (Sites d L))) :
    labelMean d L l τ v_law Y_zone f (fun v s ω => Φ₁ v s ω + Φ₂ v s ω) =
      labelMean d L l τ v_law Y_zone f Φ₁ + labelMean d L l τ v_law Y_zone f Φ₂ := by
  unfold labelMean
  rw [← v_law.mean_add]
  congr 1; funext v
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [mul_add]
  exact integral_add (h₁ v s) (h₂ v s)

lemma labelMean_sub (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ₁ Φ₂ : Observable d L l τ)
    (h₁ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₁ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (h₂ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₂ v s ω)
      (allMeasure (Sites d L) (Sites d L))) :
    labelMean d L l τ v_law Y_zone f (fun v s ω => Φ₁ v s ω - Φ₂ v s ω) =
      labelMean d L l τ v_law Y_zone f Φ₁ - labelMean d L l τ v_law Y_zone f Φ₂ := by
  have hrew : (fun v s (ω : Sites d L → Label (Sites d L)) => Φ₁ v s ω - Φ₂ v s ω) =
      fun v s ω => Φ₁ v s ω + (-1 : ℝ) * Φ₂ v s ω := by
    funext v s ω; ring
  rw [hrew, labelMean_add v_law Y_zone f Φ₁ _ h₁
    (fun v s => by
      have heq : (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          ((-1 : ℝ) * Φ₂ v s ω)) =
          fun ω => (-1 : ℝ) *
            (spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₂ v s ω) := by
        funext ω; ring
      rw [heq]; exact (h₂ v s).const_mul (-1)),
    labelMean_scale]
  ring

lemma labelMean_le (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ₁ Φ₂ : Observable d L l τ)
    (h₁ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₁ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (h₂ : ∀ v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ₂ v s ω)
      (allMeasure (Sites d L) (Sites d L)))
    (hle : ∀ v s ω, 0 < v_law.weight v → Φ₁ v s ω ≤ Φ₂ v s ω) :
    labelMean d L l τ v_law Y_zone f Φ₁ ≤ labelMean d L l τ v_law Y_zone f Φ₂ := by
  unfold labelMean
  refine v_law.mean_le fun v hv => Finset.sum_le_sum fun s _ => ?_
  exact integral_mono (h₁ v s) (h₂ v s) fun ω =>
    mul_le_mul_of_nonneg_left (hle v s ω hv) (spinLabelWeight_nonneg v _ ω)

/-- Fubini swap `𝔼_π[𝔼_σ[Φ]] = 𝔼_σ[𝔼_π[Φ]]` between a finite surface law `π` and `labelMean`. -/
lemma labelMean_comm_lawMean {ι : Type} [Fintype ι] (π : Law ι)
    (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L)
    (Φ : ι → Observable d L l τ)
    (hint : ∀ i v s, Integrable
      (fun ω => spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ i v s ω)
      (allMeasure (Sites d L) (Sites d L))) :
    π.mean (fun i => labelMean d L l τ v_law Y_zone f (Φ i)) =
      labelMean d L l τ v_law Y_zone f (fun v s ω => π.mean (fun i => Φ i v s ω)) := by
  unfold labelMean
  calc
    π.mean (fun i => v_law.mean fun v =>
        ∑ s : Outcome d L l τ v,
          ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ i v s ω
            ∂allMeasure (Sites d L) (Sites d L))
      = v_law.mean (fun v => π.mean fun i =>
          ∑ s : Outcome d L l τ v,
            ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * Φ i v s ω
              ∂allMeasure (Sites d L) (Sites d L)) := by
        unfold Law.mean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring
    _ = v_law.mean (fun v =>
          ∑ s : Outcome d L l τ v,
            ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
              π.mean (fun i => Φ i v s ω) ∂allMeasure (Sites d L) (Sites d L)) := by
        congr 1; funext v
        rw [π.mean_sum Finset.univ]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold Law.mean
        have hpull : ∀ i : ι,
            π.weight i * (∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
              Φ i v s ω ∂allMeasure (Sites d L) (Sites d L)) =
            ∫ ω, π.weight i * (spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
              Φ i v s ω) ∂allMeasure (Sites d L) (Sites d L) :=
          fun i => (integral_const_mul _ _).symm
        simp_rw [hpull]
        rw [← integral_finsetSum Finset.univ fun i _ => (hint i v s).const_mul (π.weight i)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem labelMean_const (hN : 0 < τ)
    (v_law : Law (Sites d L)) (Y_zone : Region d L) (f : Wave d L) (c : ℝ) :
    labelMean d L l τ v_law Y_zone f (fun _ _ _ => c) = c * nsq f := by
  unfold labelMean
  have hv : ∀ v : Sites d L,
      (∑ s : Outcome d L l τ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * c
          ∂allMeasure (Sites d L) (Sites d L)) = c * nsq f := by
    intro v
    have hs : ∀ s : Outcome d L l τ v,
        (∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω * c
          ∂allMeasure (Sites d L) (Sites d L)) =
        c * nsq (readWave d L l τ v Y_zone s f) := by
      intro s
      rw [integral_mul_const, (integral_spinLabelWeight v _).2,
        mul_comm]
    simp_rw [hs, ← Finset.mul_sum, sum_readWave_nsq hN]
  simp_rw [hv]
  exact v_law.mean_const _

theorem labelMean_rawPair_localTrace (hN : 0 < τ)
    (v_law : Law (Sites d L)) (Y_zone B : Region d L) (f : Wave d L) :
    labelMean d L l τ v_law Y_zone f
      (fun v s ω => (rawPair d L l v (readWave d L l τ v Y_zone s f) ω).localTrace B) =
    occupation d B f := by
  unfold labelMean
  have hv : ∀ v : Sites d L,
      (∑ s : Outcome d L l τ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          (rawPair d L l v (readWave d L l τ v Y_zone s f) ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) = occupation d B f := by
    intro v
    have hs : ∀ s : Outcome d L l τ v,
        (∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          (rawPair d L l v (readWave d L l τ v Y_zone s f) ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) =
        occupation d B (readWave d L l τ v Y_zone s f) := by
      intro s
      let φ := readWave d L l τ v Y_zone s f
      have htr : ∀ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B =
          ∑ X : Finset (Sites d L), ((X ∩ B).card : ℝ) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
        intro ω
        have h1 : (rawPair d L l v φ ω).localTrace B =
            ∑ x : Sites d L, (if x ∈ B then (1 : ℝ) else 0) *
              ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re := by
          unfold Pair.localTrace
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, spinLabelWeight_mul_rawPair_trace]
        refine Finset.sum_congr rfl fun X _ => ?_
        congr 1
        simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hint_eq : (∫ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) =
          ∫ ω, (∑ X : Finset (Sites d L), ((X ∩ B).card : ℝ) * ‖labelAmp d L l v φ ω X‖ ^ 2)
            ∂allMeasure (Sites d L) (Sites d L) :=
        integral_congr_ae (Filter.Eventually.of_forall htr)
      exact hint_eq.trans (integral_labelAmp_holes_expect (l := l) v φ (fun X => ((X ∩ B).card : ℝ))).2
    exact (Finset.sum_congr rfl fun s _ => hs s).trans
      (sum_readWave_occupation (l := l) hN v Y_zone B f)
  have hmean_eq : v_law.mean (fun v =>
      ∑ s : Outcome d L l τ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          (rawPair d L l v (readWave d L l τ v Y_zone s f) ω).localTrace B
          ∂allMeasure (Sites d L) (Sites d L)) =
      v_law.mean (fun _ => occupation d B f) := by
    congr 1; funext v; exact hv v
  exact hmean_eq.trans (v_law.mean_const _)

theorem labelMean_scalePair_rawPair_localTrace (hN : 0 < τ)
    (v_law : Law (Sites d L)) (Y_zone : Region d L)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (f : Wave d L) :
    labelMean d L l τ v_law Y_zone f
      (fun v s ω => (scalePair (rawPair d L l v (readWave d L l τ v Y_zone s f) ω) u hu).localTrace
        Finset.univ) =
    weightedOccupation u f := by
  unfold labelMean
  have hv : ∀ v : Sites d L,
      (∑ s : Outcome d L l τ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          (scalePair (rawPair d L l v (readWave d L l τ v Y_zone s f) ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) = weightedOccupation u f := by
    intro v
    have hs : ∀ s : Outcome d L l τ v,
        (∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          (scalePair (rawPair d L l v (readWave d L l τ v Y_zone s f) ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) =
        weightedOccupation u (readWave d L l τ v Y_zone s f) := by
      intro s
      let φ := readWave d L l τ v Y_zone s f
      have htr : ∀ ω, spinLabelWeight d L l v φ ω *
          (scalePair (rawPair d L l v φ ω) u hu).localTrace Finset.univ =
          ∑ X : Finset (Sites d L), blockCount u X * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
        intro ω
        rw [scalePair_localTrace, spinLabelWeight_mul_rawPair_trace]
        rfl
      have hint_eq : (∫ ω, spinLabelWeight d L l v φ ω *
          (scalePair (rawPair d L l v φ ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) =
          ∫ ω, (∑ X : Finset (Sites d L), blockCount u X * ‖labelAmp d L l v φ ω X‖ ^ 2)
            ∂allMeasure (Sites d L) (Sites d L) :=
        integral_congr_ae (Filter.Eventually.of_forall htr)
      rw [hint_eq, (integral_labelAmp_holes_expect (l := l) v φ (blockCount u)).2,
        weightedOccupation_eq_blockCount]
    exact (Finset.sum_congr rfl fun s _ => hs s).trans
      (sum_readWave_weightedOccupation (l := l) hN v Y_zone u f)
  have hmean_eq : v_law.mean (fun v =>
      ∑ s : Outcome d L l τ v,
        ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Y_zone s f) ω *
          (scalePair (rawPair d L l v (readWave d L l τ v Y_zone s f) ω) u hu).localTrace Finset.univ
          ∂allMeasure (Sites d L) (Sites d L)) =
      v_law.mean (fun _ => weightedOccupation u f) := by
    congr 1; funext v; exact hv v
  exact hmean_eq.trans (v_law.mean_const _)

end WeakExchange.Flex
