-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotTrial
public import WeakExchange.ForcedFullAllBudget
public import WeakExchange.JointHotCut
import Mathlib

/-! # The modified interior and full exterior on the same surface cubes -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}


open GlueAverage FullCharge GluePrice JointState HotCubes CrudeApply.Strip MeasureTheory
open scoped Classical
variable {g f₀ : Wave .d3 L} {O S : Region .d3 L} {θ ς ζ μ a c B : ℝ} {h k kc : ℕ}

def slopeCap := kappaConst .d3 + 1
def interiorRate := JointHotCut.areaCost .d3 slopeCap
def hotRate := max 0 (interiorRate + ForcedFull.totalHotFactor .d3 24)
def coldRate := max (max 1 (2 * nearConst .d3)) (max (totalAreaFactor .d3 24)
  (FullKeepMany.shellFactor .d3 24))

lemma coldRate_one : 1 ≤ coldRate := (le_max_left _ _).trans (le_max_left _ _)
lemma coldRate_area : totalAreaFactor .d3 24 ≤ coldRate :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma coldRate_empty : FullKeepMany.shellFactor .d3 24 ≤ coldRate :=
  (le_max_right _ _).trans (le_max_right _ _)

def cellBill (R w ς ζ : ℝ) (q : ℕ) (O : Region .d3 L) (Q B V : Sites .d3 L → ℝ) : ℝ :=
  let H := hotCubes .d3 q R O Q B
  let s := (q:ℝ)/R
  (∑ z ∈ H, (ForcedFull.totalHotFactor .d3 24 * s^2 +
        FullKeepMany.shellFactor .d3 24 * V z)) +
    ∑ z ∈ surfaceCubes .d3 q O \ H,
      (totalAreaFactor .d3 24 / w * s^2 +
        FullKeepMany.shellFactor .d3 24 * V z +
        totalBadFactor .d3 w ς ζ 24 * B z)

def stripBill (R : ℝ) (q : ℕ) (O : Region .d3 L) (Q B : Sites .d3 L → ℝ) : ℝ :=
  interiorRate * ((q:ℝ)/R)^2 * (hotCubes .d3 q R O Q B).card +
    R^2 * (2 * nearConst .d3 * ∑ z ∈ coldCubes .d3 q R O Q B, Q z)

lemma hot_bill (_hR : 0 < R) (hw : 0 < w) (q : ℕ) (O : Region .d3 L)
    (Q B V : Sites .d3 L → ℝ) (hQ : ∀ z, 0 ≤ Q z) (hV : ∀ z, 0 ≤ V z)
    (ς ζ : ℝ) :
    stripBill R q O Q B + cellBill R w ς ζ q O Q B V ≤
      ∑ z ∈ surfaceCubes .d3 q O, FirstPrice.charge ((q:ℝ)/R) w hotRate coldRate
        (totalBadFactor .d3 w ς ζ 24) (R^2 * Q z) (B z) (V z) := by
  let H := hotCubes .d3 q R O Q B
  let X := surfaceCubes .d3 q O
  let s := (q:ℝ)/R
  have hh : H ⊆ X := hotCubes_subset_surfaceCubes ..
  have hcold : coldCubes .d3 q R O Q B = X \ H := by
    ext z
    simp [coldCubes,X,H,HotCubes.hotCubes]
    tauto
  have hot : interiorRate*s^2*H.card = ∑ _ ∈ H, interiorRate*s^2 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold stripBill cellBill
  dsimp only
  rw [hcold,hot,Finset.mul_sum,Finset.mul_sum,add_add_add_comm,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_sdiff hh,add_comm]
  refine add_le_add (Finset.sum_le_sum fun z hz => ?_) (Finset.sum_le_sum fun z hz => ?_)
  · have ht : ((q:ℝ)/R)^2 < R^2*Q z + B z := (Finset.mem_filter.mp hz).2
    rw [FirstPrice.charge,ite_eq_left ht]
    have ha := mul_le_mul_of_nonneg_right (show interiorRate + ForcedFull.totalHotFactor .d3 24 ≤
      hotRate from le_max_right _ _) (sq_nonneg s)
    have hb := mul_le_mul_of_nonneg_right coldRate_empty (hV z)
    have hn := mul_nonneg (div_nonneg (zero_le_one.trans coldRate_one) hw.le) (sq_nonneg s)
    unfold s at *
    linarith only [ha,hb,hn]
  · obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
    have ht : ¬ ((q:ℝ)/R)^2 < R^2*Q z + B z :=
      fun h => hz' (Finset.mem_filter.mpr ⟨hz,h⟩)
    rw [FirstPrice.charge,ite_eq_right ht]
    have ha := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right coldRate_area hw.le)
      (sq_nonneg s)
    have hb := mul_le_mul_of_nonneg_right coldRate_empty (hV z)
    have hc := mul_le_mul_of_nonneg_right (show 2 * nearConst .d3 ≤ coldRate from
      (le_max_right _ _).trans (le_max_left _ _)) (mul_nonneg (sq_nonneg R) (hQ z))
    unfold s at *
    linarith only [ha,hb,hc]

end WeakExchange.SmoothCollar
