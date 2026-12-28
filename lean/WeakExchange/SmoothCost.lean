-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FirstArea
public import WeakExchange.TextureTest
import Mathlib

/-! # Charging the empty volume on the actual smooth partition -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

/-- Volume of empty cells is controlled on each boundary cube using the
same smooth outcomes as the bad charge. No empty-cell comparison across
different partitions is required. -/
theorem smooth_total (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L q m l M r : ℕ} [NeZero L] (hp : Geometry.ValidCellParams L m l)
      (D : Grid d L q) {R w J b τ η C₁ C₂ Cw νe νb : ℝ} (K : Cells d L R w)
      {u : Sites d L → Kind} {f : Wave d L} (hτ : 0 < τ),
      0 < J → R = polaronR d (4/J) → 0 < R → 1 ≤ w → w ≤ 3*((q:ℝ)/R) →
      0 ≤ b → 0 ≤ η → 2*η ≤ b → 0 ≤ C₁ → 0 ≤ Cw → νe ≤ 16*b → Cw*νb ≤ 1/w →
      10 ≤ r → r+10 ≤ M → D.allowed J b M u f → nsq f = 1 →
      let O := outerRegion d L q u r
      let s := (q:ℝ)/R
      let γ := stateGamma d R C₂ q (smoothPartBeta hp hτ q K η f) f
      let E := smoothPartEmpty hp hτ q K η f
      ∑ z ∈ surfaceCubes d q O, glueCost d s w C₁ Cw νe νb E γ z ≤
        collarPayment d s w b ((C₁+1)*(1+(B+16))) ((C₁+1)*C*3^d.toNat+Cw)
          (collarBoundary d q O) (fun z => min (γ z) (s^d.toNat)) := by
  obtain ⟨B,C,hB,hC,he⟩ := smoothPartEmpty_collarBoundary_le d
  refine ⟨B,C,hB,hC,?_⟩
  intro L q m l M r _ hp D R w J b τ η C₁ C₂ Cw νe νb K u f hτ hJ hRJ hR hw hw3 hb hη heη
    h₁ hwc hoe hob hr hrM hf hn O s γ E
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hβ (z) : smoothPartBeta hp hτ q K η f z ≤ γ z :=
    le_add_of_nonneg_right (le_max_left _ _)
  have hγ (z) : 0 ≤ γ z := (smoothPartBeta_nonneg ..).trans (hβ z)
  apply sum_surface_price (surfaceCubes d q O) _ (fun z => le_min (hγ z) (by positivity)) hs
    (zero_lt_one.trans_le hw) (by positivity) hwc hb (by positivity) hC.le
  intro z hz
  refine glueCost_le hs (zero_lt_one.trans_le hw) h₁ hoe hob hb hB.le hC.le E γ z hγ ?_
  have h := he hp D K hτ hJ hRJ hR hw hw3 hb hη heη hr hrM hf hn z
    (surfaceCubes_subset_collarBoundary O hz)
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC.le))
  exact Finset.sum_le_sum fun y _ => min_le_min_right _ (hβ y)

/-- Only the sum of the truncated bad-cell defects needs to be
transported. A surface error and the entire kinetic excess are allowed. -/
def Transfer (d : Dim) (s w t D : ℝ) (T : Region d L)
    (β γ : Sites d L → ℝ) : Prop :=
  t * ∑ z ∈ T, min (β z) (s^d.toNat) ≤
    1/w * s^d.toNat * T.card + D * ∑ z ∈ T, min (γ z) (s^d.toNat)

lemma transfer_payment {s A t D : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 ≤ t)
    {T : Region d L} {β β' : Sites d L → ℝ} (hβ : ∀ z, 0 ≤ β z) (hβ' : ∀ z, 0 ≤ β' z)
    (h : Transfer d s w t D T β (stateGamma d R C₂ q β' f)) :
    collarPayment d s w b A t T (fun z => min (stateGamma d R C₂ q β f z) (s^d.toNat)) ≤
      collarPayment d s w b (A+1) (t+D) T (fun z => min (stateGamma d R C₂ q β' f z) (s^d.toNat)) := by
  let γ := stateGamma d R C₂ q β' f
  let g := fun z => min (γ z) (s^d.toNat)
  have hpoint (z) : min (stateGamma d R C₂ q β f z) (s^d.toNat) ≤ min (β z) (s^d.toNat) + g z := by
    have hn : 0 ≤ g z :=
      le_min (add_nonneg (hβ' z) (le_max_left _ _)) (by positivity)
    rcases le_total (β z) (s^d.toNat) with h₀|h₀
    · rw [min_eq_left h₀]
      refine (TruncatedPair.min_add_le_add_min (hβ z) (by positivity)).trans ?_
      exact add_le_add le_rfl (min_le_min_right _ (le_add_of_nonneg_left (hβ' z)))
    · rw [min_eq_right h₀]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right hn)
  have hsum := Finset.sum_le_sum (s := T) (fun z _ => hpoint z)
  rw [Finset.sum_add_distrib] at hsum
  have hd : s^d.toNat = s^(d.toNat-1)*s := by
    rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide)]
  have hbase : 0 ≤ b*s^(d.toNat-1)*T.card := by positivity
  unfold collarPayment
  unfold Transfer at h
  dsimp only [g,γ] at hsum
  apply le_of_mul_le_mul_left _ hs
  simp only [← mul_assoc, mul_add, mul_div_cancel₀ _ hs.ne']
  have hh := mul_le_mul_of_nonneg_left hsum ht
  rw [hd] at h hh ⊢
  linarith only [h,hh,mul_nonneg hs.le hbase]

end WeakExchange.SmoothCollar
