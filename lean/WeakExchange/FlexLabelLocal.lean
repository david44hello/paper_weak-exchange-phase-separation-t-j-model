-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.LabelLocal to smooth readings on rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLabelSample
public import WeakExchange.FlexLeakLaw
public import WeakExchange.CrudeSigma
import Mathlib

/-! # Local losses on nonvoid zones and on the full reference torus -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open WeakExchange.Outside
open scoped BigOperators Matrix ComplexOrder

/-- The full-zone reference estimate is uniform in the mesh and the shift law.
There is no phase resolution error in this estimate. -/
theorem reference_loss_bound (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] {L l : ℕ} [NeZero L] {R τ : ℝ},
      1 ≤ l → 20 * (2*l+2) ≤ L → 0 < τ → 0 < R →
      ∀ (π : Law (Sites d L)) (f : Wave d L),
      labelMean d L l τ π Finset.univ f (traceLoss d L l τ Finset.univ f Finset.univ) ≤
        C / τ * ((l : ℝ) / R) ^ 2 * (R ^ 2 * kinetic d Finset.univ f) := by
  obtain ⟨C,hC,h⟩ := Reading.local_leakage d
  refine ⟨C,hC,?_⟩
  intro _ L l _ R τ hl hL ht hR π f
  have hlL : l ≤ L := by omega
  let r := (loopLen d.toNat (2*l) : ℝ)
  unfold labelMean traceLoss
  refine (π.mean_le (g := fun _ => C / τ * ((l : ℝ) / R) ^ 2 *
    (R ^ 2 * kinetic d Finset.univ f)) ?_).trans (π.mean_const _).le
  intro v _
  simp only [integral_read_trace, lowExchangeRegion, Finset.inter_univ]
  have he := h ht hl hL (le_refl r) (parts_disjoint v)
    (Finset.eq_univ_of_forall (parts_cover (l := l) v)) (parts_card hl hlL v)
    (parts_diam hl hlL v) Finset.univ f
  refine he.trans ((mul_le_mul_of_nonneg_left
    (Crude.kinetic_mono (Finset.subset_univ _) f) (by positivity)).trans_eq ?_)
  field_simp

/-- The full-zone bound in the numerical form used by the reference estimates.
The nonnegative allowance is the only dependence on the resolution parameter. -/
theorem reference_loss_budget (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] {L l N : ℕ} [NeZero L] [NeZero N] {R τ : ℝ},
      2 ≤ N → 1 ≤ l → 20 * (2*l+2) ≤ L → 0 < τ → 0 < R →
      ∀ (π : Law (Sites d L)) (f : Wave d L),
      labelMean d L l τ π Finset.univ f (traceLoss d L l τ Finset.univ f Finset.univ) ≤
        C / τ * ((l : ℝ) / R) ^ 2 * (R ^ 2 * kinetic d Finset.univ f) +
          13 / (τ * (N : ℝ)) * occupation d Finset.univ f := by
  obtain ⟨C,hC,h⟩ := reference_loss_bound d
  refine ⟨C,hC,?_⟩
  intro _ L l N _ _ R τ _ hl hL ht hR π f
  exact le_add_of_le_of_nonneg (h hl hL ht hR π f)
    (mul_nonneg (by positivity) (Crude.occupation_nonneg ..))

/-- One local trace bound controls both the occupation loss and the charge comparison.
No condition is imposed on the leaf kinds of adjacent cubes. -/
theorem mean_traceLoss (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] {L q l N M : ℕ} [NeZero L] [NeZero N] (D : Grid d L q)
      {R w τ J b : ℝ} {u : Sites d L → Kind} {f : Wave d L},
      D.allowed J b M u f → 2 ≤ N → 1 ≤ l → 2 * l ≤ q → 20 * (2 * l + 2) ≤ L →
      0 < τ → 0 < R → 21 * w * R + (loopLen d.toNat (2*l) : ℝ) ≤ q →
      ∀ (π : Law (Sites d L)) (a : Sites d L), a ∈ corners d L q →
      let Z := nonVoidZone d L q u
      labelMean d L l τ π Z f (traceLoss d L l τ Z f (lossRegion d L q R w a)) ≤
        C / τ * ((l : ℝ) / R) ^ 2 * Absorb.cubeKinetic d R q f a +
        13 / (τ * (N : ℝ)) * occupation d (Absorb.fiveCube d L q a) f := by
  obtain ⟨C,hC,hlocal⟩ := local_outside_nonVoidZone_le d
  refine ⟨C,hC,?_⟩
  intro _ L q l N M _ _ D R w τ J b u f hf _ hl _ hL hτ hR hscale π a ha Z
  let r := (loopLen d.toNat (2*l) : ℝ)
  let A := lossRegion d L q R w a
  have hfive : thicken d r A ⊆ Absorb.fiveCube d L q a :=
    (Crude.thicken_thicken_subset _).trans
      (thicken_subset_five D ha (by rw [add_comm]; exact hscale))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (Crude.occupation_nonneg ..))
  unfold labelMean traceLoss
  refine (π.mean_le (g := fun _ => C / τ * ((l : ℝ) / R) ^ 2 *
    Absorb.cubeKinetic d R q f a) ?_).trans (π.mean_const _).le
  intro v _
  exact (hlocal L q l D hl hL hτ hR (le_refl r) v A hf.1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Crude.kinetic_mono hfive f) (sq_nonneg R)) (by positivity))

end WeakExchange.Flex
