-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothMatch
public import WeakExchange.SecondCrudeBVFull
public import WeakExchange.SecondAngle
import Mathlib

/-! # Compare the measured prices at fixed coefficients -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

open GlueAverage SecondCrude SecondCrude.BV GluePrice JointState
variable {g : Wave .d3 L} {O : Region .d3 L} {η' ς ζ A C₁ Cw : ℝ}

def referenceRate (ς : ℝ) :=
  referenceConstant (referenceAngle ς) ς + FullCharge.totalAreaFactor .d3 24

/-- Cost using the actual translated right strip and all its active cells. -/
def referenceCost (hp : CellParams L m l) (K : Cells .d3 L R w) (O : Region .d3 L)
    (τ η' ς ζ : ℝ) (hg : nsq g = 1)
    (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty)
    (a : Draw .d3 L q m l) (t : Sites .d3 L) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  (∑ z ∈ surfaceCubes .d3 q O, stripPrice hp (gap R w) O z ς ζ R τ hg hj a t) +
    ∑ z ∈ surfaceCubes .d3 q O, fullPrice hv K O τ η' ς ζ 24 hg hj z a t

lemma first_mono (hR : 0 < R) (hq : 2 ≤ q) (hp : Geometry.ValidCellParams L m l)
    (K : Cells .d3 L R w) (hτ : 0 < τ) (f : Wave .d3 L) (O : Region .d3 L)
    (C₂ a η : ℝ) {c D : ℝ} (hc : c ≤ C₁) (hD : D ≤ Cw) :
    let γ := stateGamma .d3 R C₂ q (smoothPartBeta hp hτ q K η f) f
    let E := smoothPartEmpty hp hτ q K η f
    firstPrice q R w a c D O E γ ≤ firstPrice q R w a C₁ Cw O E γ := by
  intro γ E
  have hs : 0 < (q:ℝ)/R := by positivity
  refine Finset.sum_le_sum fun z _ => add_le_add (add_le_add le_rfl ?_) ?_
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hs.le)
      (FirstPrice.smooth_empty_nonneg hp hτ q K η f z hR)
  · have hγ : 0 ≤ γ z :=
      add_nonneg (smoothPartBeta_nonneg ..) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hs.le)
      (le_min hγ (by positivity))

lemma smooth_fractions_nonneg (hp : Geometry.ValidCellParams L m l) (hτ : 0 < τ)
    (q : ℕ) (K : Cells .d3 L R w) (η : ℝ) (g : Wave .d3 L)
    (O : Region .d3 L) (hR : 0 < R) :
    0 ≤ surfaceMean q O (emptyFraction hp hτ q K η g) ∧
    0 ≤ surfaceMean q O (badFraction hp hτ q K η g) := by
  have hv (z) : 0 ≤ vol .d3 R (enlarged .d3 L q z) := by unfold vol; positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg ((Outside.unifSiteLaw .d3 L).nonnegative t)
        (div_nonneg (FirstPrice.smooth_empty_nonneg hp hτ q K η (shift t g) z hR) (hv z)))
      (Nat.cast_nonneg _)
  · exact div_nonneg (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg ((Outside.unifSiteLaw .d3 L).nonnegative t)
        (div_nonneg (smoothPartBeta_nonneg hp hτ q K η (shift t g) z) (hv z)))
      (Nat.cast_nonneg _)

theorem reference_le (hq : 2 ≤ q) (hp : CellParams L m l) (D : Grid .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (h₁ : emptyRate 24 ≤ C₁) (hcw : fullBadRate w η ς ζ 24 ≤ Cw)
    (hg : nsq g = 1) (u : Sites .d3 L → Kind) (r : ℕ) :
    let O := outerRegion .d3 L q u r
    let hv := validCellParams_iff_cellParams.mpr hp
    let νe := surfaceMean q O (emptyFraction hv hτ q K η g)
    let νb := surfaceMean q O (badFraction hv hτ q K η g)
    ∀ (hj : ∀ a : Draw .d3 L q m l, (right (gap R w) O a).Nonempty),
    avg hq (fun a t => ∑ z ∈ surfaceCubes .d3 q O, stripPrice hp (gap R w) O z ς ζ R τ hg hj a t) ≤
      referenceConstant (referenceAngle ς) ς / w * area q R O →
    avg hq (referenceCost hp K O τ η' ς ζ hg hj) ≤
      secondPrice q R w (referenceRate ς) C₁ Cw νe νb O := by
  intro O hv νe νb hj hstrip
  have hS : outerCorners .d3 L q u r ⊆ corners .d3 L q := Finset.filter_subset _ _
  have h := mean_cubePrice_sum hq D hv hS K hw hR hl hs hτ ha hb hc he hg
    (by norm_num : (0:ℝ) ≤ 24) ς ζ hj
  have hr := zero_lt_one.trans_le hR
  obtain ⟨hem,hbm⟩ := smooth_fractions_nonneg hv hτ q K η g O hr
  unfold avg referenceCost
  simp only [Law.mean_add]
  refine (add_le_add hstrip h).trans ?_
  unfold secondPrice referenceRate
  rw [show (outerCorners .d3 L q u r).biUnion (cube q) = O from rfl, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (area_nonneg q hr O)
  rw [add_div]
  change 0 ≤ νe at hem
  change 0 ≤ νb at hbm
  dsimp only [νe,νb] at *
  linarith only [mul_le_mul_of_nonneg_right h₁ hem,mul_le_mul_of_nonneg_right hcw hbm]

end WeakExchange.SmoothCollar
