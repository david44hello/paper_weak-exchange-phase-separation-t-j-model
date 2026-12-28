-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.FiniteLabels to smooth readings on rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexMeanLaw
public import WeakExchange.WeightedMoments
public import WeakExchange.JointReadLabels
import Mathlib

/-! # A finite simultaneous law for shifts, smooth readings and spin labels -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open WeakExchange.Outside
open scoped BigOperators Matrix ComplexOrder

variable [Mesh] {d : Dim} {L l : ℕ} [NeZero L] {τ : ℝ}

theorem finite_label_law {ι : Type} [Fintype ι] (hτ : 0 < τ)
    (π : Law (Sites d L)) (Z : Region d L) {f : Wave d L} (hf : nsq f = 1)
    (F : ι → Observable d L l τ)
    (hi : ∀ j, SummableLabel l τ Z f (F j)) :
    ∃ (n : ℕ) (ν : Law (Fin n)) (v : Fin n → Sites d L)
      (a : ∀ i, Outcome d L l τ (v i)) (ω : Fin n → Sites d L → Label (Sites d L)),
      (∀ i, 0 < spinLabelWeight d L l (v i) (readWave d L l τ (v i) Z (a i) f) (ω i)) ∧
      ∀ j, ν.mean (fun i => F j (v i) (a i) (ω i)) = labelMean d L l τ π Z f (F j) := by
  classical
  let A := Σ v : Sites d L, Outcome d L l τ v
  let B := Sites d L → Label (Sites d L)
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let ρ := allMeasure (Sites d L) (Sites d L)
  have : IsFiniteMeasure ρ := isFiniteMeasure_allMeasure d L
  let μ : Measure (A × B) := Measure.count.prod ρ
  let w (z : A × B) := π.weight z.1.1 *
    spinLabelWeight d L l z.1.1 (readWave d L l τ z.1.1 Z z.1.2 f) z.2
  have hm : Measurable w := measurable_from_prod_countable_right fun t =>
    (measurable_const (a := π.weight t.1)).mul (measurable_spinLabelWeight (l := l) t.1
      (readWave d L l τ t.1 Z t.2 f))
  have hn (z) : 0 ≤ w z := mul_nonneg (π.nonnegative _) (spinLabelWeight_nonneg ..)
  have hw : Integrable w μ := JointState.integrable_read_prod fun t =>
    (integral_spinLabelWeight (l := l) t.1 (readWave d L l τ t.1 Z t.2 f)).1.const_mul (π.weight t.1)
  have hmass : (∫ z, w z ∂μ) = 1 := by
    rw [← hf,← one_mul (nsq f),← labelMean_const (l := l) hτ π Z f 1]
    unfold μ
    rw [integral_prod _ hw,integral_count]
    dsimp [A,B,w,ρ]
    rw [Fintype.sum_sigma]
    simp only [labelMean,Law.mean,integral_const_mul,Finset.mul_sum,mul_one]
  let G (j : ι) (z : A × B) := F j z.1.1 z.1.2 z.2
  have hG (j) : Integrable (fun z => w z * G j z) μ := by
    refine JointState.integrable_read_prod fun t => ?_
    simp only [w,G,mul_assoc]
    exact (hi j t.1 t.2).const_mul (π.weight t.1)
  obtain ⟨n,ν,x,hx,he⟩ := Moments.weighted_law hm hn hw hmass G hG
  refine ⟨n,ν,fun i => (x i).1.1,fun i => (x i).1.2,fun i => (x i).2,?_,?_⟩
  · intro i
    exact pos_of_mul_pos_right (hx i) (π.nonnegative _)
  · intro j
    refine (he j).trans ?_
    unfold μ
    rw [integral_prod _ (hG j),integral_count]
    dsimp [A,B,w,ρ,G]
    rw [Fintype.sum_sigma]
    simp only [labelMean,Law.mean,mul_assoc,integral_const_mul,Finset.mul_sum]

end WeakExchange.Flex
