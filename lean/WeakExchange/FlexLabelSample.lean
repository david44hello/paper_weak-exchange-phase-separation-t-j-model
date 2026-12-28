-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.LabelSample, LabelLaw and OutsideSurface to smooth readings on rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexFiniteLabels
public import WeakExchange.FlexLabelCharge
public import WeakExchange.FlexLabelOccupancy
public import WeakExchange.FlexMoments
public import WeakExchange.LabelLocal
import all WeakExchange.OutsideSurface
import Mathlib

/-! # One finite sample for the three cube observations and any further costs -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open WeakExchange.Outside
open scoped BigOperators Matrix ComplexOrder

variable [Mesh] {d : Dim} {L q l : ℕ} [NeZero L] {τ : ℝ}

lemma integrable_spinLabelWeight_untruncBadCharge {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (v : Sites d L) (Ω Y : Region d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable
      (fun ω => spinLabelWeight d L l v φ ω *
        untruncBadCharge K η Ω (rawPair d L l v φ ω) Y)
      (allMeasure (Sites d L) (Sites d L)) := by
  open Classical in
  unfold untruncBadCharge
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => ?_
  let B := K.large a
  have htr_meas : Measurable fun ω => (rawPair d L l v φ ω).localTrace B := by
    unfold Pair.localTrace
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => ?_
    simpa only [rawPair_Γ, Function.comp_def] using
      Complex.continuous_re.measurable.comp (measurable_rawDensityMatrix (l := l) v φ (x, i) (x, i))
  have hfull_ms : MeasurableSet {ω | untruncFull R η Ω (rawPair d L l v φ ω) B} :=
    measurableSet_untruncFull_family R η Ω B
      (fun ω => (rawPair d L l v φ ω).χ) (fun x i => measurable_labelSpinor (l := l) v x i)
      (fun ω => (rawPair d L l v φ ω).Γ)
      (fun p q => by simpa only [rawPair_Γ] using measurable_rawDensityMatrix (l := l) v φ p q)
  have hemp_ms : MeasurableSet {ω | untruncEmpty R η Ω (rawPair d L l v φ ω) B} := by
    unfold untruncEmpty
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ d.toNat ≤ η
    · simp only [hc, true_and]; exact measurableSet_le htr_meas measurable_const
    · simp [hc]
  have hbad_ms : MeasurableSet {ω | untruncBad R η Ω (rawPair d L l v φ ω) B} :=
    hfull_ms.compl.inter hemp_ms.compl
  have hmeas : Measurable fun ω =>
      if untruncBad R η Ω (rawPair d L l v φ ω) B then
        1 + (rawPair d L l v φ ω).localTrace B else 0 :=
    Measurable.ite hbad_ms (measurable_const.add htr_meas) measurable_const
  refine (((integral_spinLabelWeight (d := d) (L := L) (l := l) v φ).1).mul_const
      (1 + (B.card : ℝ))).mono'
    ((measurable_spinLabelWeight (l := l) v φ).mul hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg (l := l) v φ ω)]
  refine mul_le_mul_of_nonneg_left ?_ (spinLabelWeight_nonneg (l := l) v φ ω)
  split_ifs
  · have htr_nn : 0 ≤ (rawPair d L l v φ ω).localTrace B :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((rawPair d L l v φ ω).positive.diag_nonneg (i := (x, i)))).1
    have htr_le : (rawPair d L l v φ ω).localTrace B ≤ (B.card : ℝ) := by
      calc
        ∑ x ∈ B, ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re
          ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => (rawPair d L l v φ ω).row_mass x
        _ = (B.card : ℝ) := by simp
    rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [abs_zero]; positivity

structure Sample (l : ℕ) (τ : ℝ) (Z : Region d L) (f : Wave d L) where
  n : ℕ
  ν : Law (Fin n)
  v : Fin n → Sites d L
  s : ∀ i, Outcome d L l τ (v i)
  ω : Fin n → Sites d L → Label (Sites d L)
  positive : ∀ i, 0 < spinLabelWeight d L l (v i) (readWave d L l τ (v i) Z (s i) f) (ω i)

variable {Z : Region d L} {f : Wave d L} {R w : ℝ}
namespace Sample
variable (X : Sample l τ Z f)
def raw (i : Fin X.n) :=
  rawPair d L l (X.v i) (readWave d L l τ (X.v i) Z (X.s i) f) (X.ω i)
def cut (i : Fin X.n) :=
  truncPair d L l (X.v i) (lowExchangeRegion d L l τ (X.v i) Z (X.s i))
    (readWave d L l τ (X.v i) Z (X.s i) f) (X.ω i)
def avg (F : Observable d L l τ) := X.ν.mean fun i => F (X.v i) (X.s i) (X.ω i)
def Exact (π : Law (Sites d L)) (F : Observable d L l τ) : Prop :=
  X.avg F = labelMean d L l τ π Z f F
end Sample

/-- Quadrature for any finite cost family, including a reference state without a grid. -/
theorem sample_exact (hτ : 0 < τ) (hf : nsq f = 1) (π : Law (Sites d L)) (Z : Region d L)
    {ι : Type} [Fintype ι] (F : ι → Observable d L l τ) (hi : ∀ j, SummableLabel l τ Z f (F j)) :
    ∃ X : Sample l τ Z f, ∀ j, X.Exact π (F j) := by
  obtain ⟨n,ν,v,s,ω,hp,he⟩ := finite_label_law hτ π Z hf F hi
  exact ⟨⟨n,ν,v,s,ω,hp⟩,he⟩

def betaObs (l : ℕ) (K : Cells d L R w) (τ η : ℝ) (Z : Region d L)
    (f : Wave d L) (Y : Region d L) : Observable d L l τ := fun v s ω =>
  untruncBadCharge K (2*η) (lowExchangeRegion d L l τ v Z s)
    (rawPair d L l v (readWave d L l τ v Z s f) ω) Y

def traceLoss (d : Dim) (L l : ℕ) [NeZero L] (τ : ℝ) (Z : Region d L)
    (f : Wave d L) (A : Region d L) : Observable d L l τ := fun v s ω =>
  (rawPair d L l v (readWave d L l τ v Z s f) ω).localTrace
    (A \ lowExchangeRegion d L l τ v Z s)

def betaMean (l : ℕ) (q : ℕ) (π : Law (Sites d L))
    (K : Cells d L R w) (τ η : ℝ) (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :=
  let Z := nonVoidZone d L q u
  labelMean d L l τ π Z f (betaObs l K τ η Z f (enlarged d L q a))

lemma betaMean_nonneg (l : ℕ) (q : ℕ) (π : Law (Sites d L))
    (K : Cells d L R w) (τ η : ℝ) (u : Sites d L → Kind) (f : Wave d L) (a : Sites d L) :
    0 ≤ betaMean l q π K τ η u f a := by
  unfold betaMean labelMean Law.mean
  refine Finset.sum_nonneg fun v _ => mul_nonneg (π.nonnegative _) (Finset.sum_nonneg
    fun s _ => integral_nonneg fun ω => mul_nonneg (spinLabelWeight_nonneg ..) ?_)
  unfold betaObs untruncBadCharge
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => Absorb.site_diag_nonneg _ x)
  · exact le_rfl

/-- Use threshold twice as large on the untruncated kernel as on the truncated one. -/
def cubeObs (l : ℕ) (D : Grid d L q) (K : Cells d L R w) (τ η : ℝ)
    (Z : Region d L) (f : Wave d L) (a : Sites d L) : Fin 3 → Observable d L l τ :=
  ![fun v s ω => Absorb.cubeOcc (rawPair d L l v (readWave d L l τ v Z s f) ω) D R a,
    traceLoss d L l τ Z f (lossRegion d L q R w a),
    betaObs l K τ η Z f (enlarged d L q a)]

theorem summable_cubeObs (l : ℕ) (D : Grid d L q)
    (K : Cells d L R w) (τ η : ℝ) (Z : Region d L) (f : Wave d L)
    (a : Sites d L) (j : Fin 3) :
    SummableLabel l τ Z f (cubeObs l D K τ η Z f a j) := by
  intro v s
  let φ := readWave d L l τ v Z s f
  let Ω := lowExchangeRegion d L l τ v Z s
  let Y := enlarged d L q a
  fin_cases j
  · have hi := (integrable_raw_trace (l := l) v φ (fun x => D.χ a x ^ 2)).div_const
      (rhoStarConst d * ((q : ℝ) / R) ^ d.toNat)
    simp only [mul_div_assoc] at hi
    exact hi
  · exact integrable_raw_localTrace (l := l) v φ (lossRegion d L q R w a \ Ω)
  · exact integrable_spinLabelWeight_untruncBadCharge (l := l) K (2*η) v Ω Y φ

def Sample.Cubes (X : Sample l τ Z f) (π : Law (Sites d L)) (D : Grid d L q)
    (K : Cells d L R w) (η : ℝ) : Prop :=
  ∀ a j, X.Exact π (cubeObs l D K τ η Z f a j)

theorem sample_with_cubes (hτ : 0 < τ) (hf : nsq f = 1)
    (D : Grid d L q) (K : Cells d L R w) (η : ℝ)
    (π : Law (Sites d L)) (Z : Region d L)
    {ι : Type} [Fintype ι] (F : ι → Observable d L l τ) (hi : ∀ j, SummableLabel l τ Z f (F j)) :
    ∃ X : Sample l τ Z f, X.Cubes π D K η ∧ ∀ j, X.Exact π (F j) := by
  let G : ι ⊕ (Sites d L × Fin 3) → Observable d L l τ :=
    Sum.elim F fun t => cubeObs l D K τ η Z f t.1 t.2
  have hG : ∀ j, SummableLabel l τ Z f (G j) := by
    rintro (i | ⟨a,j⟩)
    · exact hi i
    · exact summable_cubeObs l D K τ η Z f a j
  obtain ⟨X,he⟩ := sample_exact hτ hf π Z G hG
  exact ⟨X,fun a j => he (.inr (a,j)),fun i => he (.inl i)⟩

end WeakExchange.Flex
