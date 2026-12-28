-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMatchBeta
public import WeakExchange.FlexMix
public import WeakExchange.SmoothBudget
public import WeakExchange.LabelLocal
import Mathlib

/-! # The surface uses the complete smooth experiment -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

def avgBeta (hp : WeakExchange.Geometry.ValidCellParams L m l)
    (K : Cells d L R w) (q : ℕ) (τ η : ℝ) (u : Sites d L → Kind) (f : Wave d L)
    (z : Sites d L) :=
  (flat (WeakExchange.Geometry.PartSample d.toNat L m l)).mean fun ω =>
    letI := jitterMesh hp ω
    betaMean l q (Outside.unifSiteLaw d L) K τ η u f z

lemma avgBeta_nonneg (hp : WeakExchange.Geometry.ValidCellParams L m l)
    (K : Cells d L R w) (q : ℕ) (τ η : ℝ) (u : Sites d L → Kind) (f : Wave d L)
    (z : Sites d L) : 0 ≤ avgBeta hp K q τ η u f z := by
  let π := flat (WeakExchange.Geometry.PartSample d.toNat L m l)
  rw [← π.mean_const 0]
  exact π.mean_le fun ω _ => by
    letI := jitterMesh hp ω
    exact betaMean_nonneg ..

lemma collar_contains (D : Grid d L q) {J : ℝ} (K : Cells d L R w)
    (hw : 0 < w) (hR : 0 < R) (hq : 21*w*R ≤ (q:ℝ))
    (hr : 10 ≤ r) (hrM : r+10 ≤ M) (hf : D.allowed J b M u f)
    {z : Sites d L} (hz : z ∈ collarBoundary d q (outerRegion d L q u r)) :
    ∀ x ∈ K.inside (enlarged d L q z), K.large x ⊆ Outside.nonVoidZone d L q u := by
  have hc := collarBoundary_subset_corners D.divides _ hz
  intro x hx y hy
  have h := Outside.thicken_subset_five D hc hq (Outside.cells_large_subset_thicken hw hR K hx hy)
  obtain ⟨a,ha,hy⟩ := Finset.mem_biUnion.mp h
  have hac := Absorb.neighborhood_subset_corners D.divides hc ha
  have hfull := full_near_collarBoundary D hr hrM hf hz ha
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨hac,by rw [hfull]; decide⟩,
    Outside.cube_subset_enlarged hac hy⟩

theorem transfer (D : Grid d L q) {J t : ℝ} (ht : 0 ≤ t) (K : Cells d L R w)
    (hp : WeakExchange.Geometry.ValidCellParams L m l) (hτ : 0 < τ)
    (hw : 0 < w) (hR : 0 < R) (hq : 21*w*R ≤ (q:ℝ))
    (hr : 10 ≤ r) (hrM : r+10 ≤ M) (hf : D.allowed J b M u f) :
    SmoothCollar.Transfer d ((q:ℝ)/R) w t t (collarBoundary d q (outerRegion d L q u r))
      (ReadingMatch.smoothPartBeta hp hτ q K η f)
      (stateGamma d R C₂ q (avgBeta hp K q τ η u f) f) := by
  unfold SmoothCollar.Transfer
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun z hz => min_le_min_right _ ?_) ht)
  rw [jitter_beta hp hτ q K η u f z (collar_contains D K hw hR hq hr hrM hf hz)]
  unfold stateGamma avgBeta
  rw [flat_mean]
  exact le_add_of_nonneg_right (le_max_left _ _)

end WeakExchange.Flex
