-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexMatchLaw
public import WeakExchange.FlexLabelSample
public import WeakExchange.Outside
import Mathlib

/-! # The complete smooth bad-charge average for jittered meshes -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body (allMeasure)
open WeakExchange.Geometry ReadingMatch
open WeakExchange.Outside (nonVoidZone unifSiteLaw)
open scoped Classical

variable {d : Dim} {L l m : ℕ} [NeZero L] {R w τ : ℝ}

/-- Conditional on the jitters the translation of the reanchored mesh is uniform.
Translate the entire draw by each site and reindex the finite sum twice. -/
theorem jitter_unif_sum (d : Dim) (hp : ValidCellParams L m l) (F : Mesh → Sites d L → ℝ) :
    (∑ ω : PartSample d.toNat L m l, F (jitterMesh hp ω) (jitterV hp ω)) =
      ∑ ω : PartSample d.toNat L m l, (unifSiteLaw d L).mean (F (jitterMesh hp ω)) := by
  let π := unifSiteLaw d L
  let G (ω : PartSample d.toNat L m l) (v : Sites d L) :=
    F (jitterMesh hp ω) (jitterV hp ω + v)
  have hshift (v : Sites d L) :
      (∑ ω, G ω v) = ∑ ω : PartSample d.toNat L m l, F (jitterMesh hp ω) (jitterV hp ω) := by
    refine Eq.trans ?_ (Equiv.sum_comp (shiftPartSample v)
      (fun ω : PartSample d.toNat L m l => F (jitterMesh hp ω) (jitterV hp ω)))
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [jitterMesh_shift, jitterV_shift]
  calc
    _ = π.mean (fun v => ∑ ω, G ω v) := by simp_rw [hshift, Law.mean_const]
    _ = ∑ ω, π.mean (G ω) := π.mean_sum Finset.univ G
    _ = _ := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact Equiv.sum_comp (Equiv.addLeft (jitterV hp ω))
        (fun v => π.weight v * F (jitterMesh hp ω) v)

lemma factorInvariant_rawBadCharge (K : Cells d L R w) (η : ℝ) (Ω Y : Region d L) :
    FactorInvariant (fun p => K.rawBadCharge η p Ω Y) := by
  intro p q _ hc hΓ
  refine Finset.sum_congr rfl fun x _ => if_congr ?_ ?_ rfl
  · simp only [Pair.badAt, Pair.fullAt, Pair.emptyAt, Pair.localTrace, hc, hΓ]
  · simp only [Pair.localTrace, hΓ]

/-- Intersecting the reading region with a mask containing every tested box
leaves both volume tests unchanged. -/
lemma rawBadCharge_inter_eq (K : Cells d L R w) (η : ℝ) {Z Y : Region d L}
    (hZ : ∀ x ∈ K.inside Y, K.large x ⊆ Z) (p : Pair d L) (Ω : Region d L) :
    K.rawBadCharge η p (Ω ∩ Z) Y = K.rawBadCharge η p Ω Y := by
  refine Finset.sum_congr rfl fun x hx => if_congr ?_ rfl rfl
  have hs := hZ x hx
  have h₁ : K.large x \ (Ω ∩ Z) = K.large x \ Ω := by
    ext y
    by_cases hy : y ∈ K.large x
    · simp [hy, hs hy]
    · simp [hy]
  have h₂ : K.large x ∩ (Ω ∩ Z) = K.large x ∩ Ω := by
    ext y
    by_cases hy : y ∈ K.large x
    · simp [hy, hs hy]
    · simp [hy]
  unfold Pair.badAt Pair.fullAt Pair.emptyAt
  rw [h₁, h₂]

/-- The inner value of `betaMean` at one translation. -/
private def betaAt [Mesh] (l : ℕ) (K : Cells d L R w) (τ η : ℝ)
    (Z : Region d L) (f : Wave d L) (Y : Region d L) (v : Sites d L) : ℝ :=
  ∑ t : Outcome d L l τ v,
    ∫ p, spinLabelWeight d L l v (readWave d L l τ v Z t f) p *
      betaObs l K τ η Z f Y v t p ∂allMeasure (Sites d L) (Sites d L)

private lemma betaAt_eq (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (K : Cells d L R w) (η : ℝ)
    (Z : Region d L) (f : Wave d L) (Y : Region d L)
    (hZ : ∀ x ∈ K.inside Y, K.large x ⊆ Z) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    betaAt l K τ η Z f Y (jitterV hp ω) =
      ∫ σ, M.fullWeight σ * K.rawBadCharge (2 * η) (M.fullPair σ) (M.fullOmega σ.1) Y
        ∂M.fullMeasure := by
  have h := jitter_spin_sum hp hτ ω f Z (fun Ω p => K.rawBadCharge (2 * η) p Ω Y)
    (fun Ω => factorInvariant_rawBadCharge K _ Ω _)
  simp only [rawBadCharge_inter_eq K (2 * η) hZ] at h
  exact (h (integrable_fullWeight_mul_rawBadCharge _ K _ Y)).2

/-- Both `smoothPartBeta` and `betaMean` use the bad-cell threshold `2 * η`. -/
theorem jitter_beta (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells d L R w) (η : ℝ) (u : Sites d L → Kind) (f : Wave d L) (z : Sites d L)
    (hZ : ∀ x ∈ K.inside (enlarged d L q z), K.large x ⊆ nonVoidZone d L q u) :
    smoothPartBeta hp hτ q K η f z =
      (∑ ω : PartSample d.toNat L m l,
        let _ : Mesh := jitterMesh hp ω
        betaMean l q (unifSiteLaw d L) K τ η u f z) /
      (Fintype.card (PartSample d.toNat L m l) : ℝ) := by
  let F : Mesh → Sites d L → ℝ := fun inst =>
    let _ : Mesh := inst
    betaAt l K τ η (nonVoidZone d L q u) f (enlarged d L q z)
  unfold smoothPartBeta
  congr 1
  refine Eq.trans ?_ (jitter_unif_sum d hp F)
  exact Finset.sum_congr rfl fun ω _ => (betaAt_eq hp hτ ω K η _ f _ hZ).symm

/-- Doubling the argument on the smooth side alone changes the threshold
to `4 * η`. For nonnegative `η` this gives the corresponding upper bound. -/
theorem jitter_beta_two_le (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells d L R w) (η : ℝ) (u : Sites d L → Kind) (f : Wave d L) (z : Sites d L)
    (hZ : ∀ x ∈ K.inside (enlarged d L q z), K.large x ⊆ nonVoidZone d L q u)
    (hη : 0 ≤ η) :
    smoothPartBeta hp hτ q K (2 * η) f z ≤
      (∑ ω : PartSample d.toNat L m l,
        let _ : Mesh := jitterMesh hp ω
        betaMean l q (unifSiteLaw d L) K τ η u f z) /
      (Fintype.card (PartSample d.toNat L m l) : ℝ) := by
  rw [← jitter_beta hp hτ q K η u f z hZ]
  unfold smoothPartBeta
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
  have hi := integrable_fullWeight_mul_rawBadCharge M K
  refine integral_mono (hi _ _) (hi _ _) fun σ => ?_
  exact mul_le_mul_of_nonneg_left (rawBadCharge_anti_eta K (by linarith) _ _ _)
    (M.fullWeight_nonneg σ)

end WeakExchange.Flex
