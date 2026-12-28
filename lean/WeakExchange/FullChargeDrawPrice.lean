-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeDrawGeometry
import Mathlib

/-! # Cold cube prices on the original surface -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

open HubbardCoexistence.Phys MeasureTheory CellSurface GlueAverage
open WeakExchange.Geometry CrudeApply

variable {d : Dim} {L q p l kc h k : ℕ} [NeZero L]
  {R w ς ζ η μ τ : ℝ} {I O S : Region d L} {f g : Wave d L}

/-- U is the region being snapped. On the second side it is the outer
region. In both cases the cube index will run over the original surface. -/
def drawCubePrice (hp : ValidCellParams L p l) (K : Cells d L R w)
    (U : Region d L) (a : Sample d L q p l) (τ ς ζ η : ℝ) (kc : ℕ)
    (hf : nsq f = 1) (hi : (inside U a).Nonempty) (t : Sites d L) :=
  R^2 * qOn (inside U a) (boxAt hp a.2) (boxes U a) (cube q t) ς ζ R kc τ
      (boxes U a) (GlueAverage.embed f) +
    cubePrice (primary hp U a τ (embed_unit hf) hi) K q η ς ζ 24 t

lemma drawCubePrice_nonneg (hp : ValidCellParams L p l) (K : Cells d L R w)
    (hr : 0 < R) (hw : 0 < w) (U : Region d L) (a : Sample d L q p l)
    (τ ς ζ η : ℝ) (kc : ℕ) (hf : nsq f = 1) (hi : (inside U a).Nonempty) (t : Sites d L) :
    0 ≤ drawCubePrice hp K U a τ ς ζ η kc hf hi t := by
  have ha := totalAreaFactor_nonneg d (by norm_num : (0:ℝ) ≤ 24)
  have hb := totalBadFactor_pos d hw (by norm_num : (0:ℝ) ≤ 24) ς ζ
  have hc := FullKeepMany.shellFactor_pos (by norm_num : (0:ℝ) ≤ 24) d
  unfold drawCubePrice cubePrice
  refine add_nonneg (mul_nonneg (sq_nonneg _) (qOn_nonneg ..)) (add_nonneg
    (add_nonneg (by positivity) (mul_nonneg hc.le ?_)) (mul_nonneg hb.le ?_))
  · exact cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le _ _ _ _ _ _
  · exact cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _

/-- Replace one strip by the physical qOn tests from the same exchange
partition. Both placements can use the same proof and the same cutoff. -/
theorem sideBudget_le_draw (hp : ValidCellParams L p l) (K : Cells d L R w)
    (H : SpinScales d L R w ς ζ η kc) (hτ : 0 < τ)
    (hd : q ∣ L) (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (U : Region d L) (a : Sample d L q p l)
    (hf : nsq f = 1) (hi : (inside U a).Nonempty)
    (hloc : ExceptionMap.Localized R w q O (inside U a)) :
    sideBudget (primary hp U a τ (embed_unit hf) hi) K O ς ζ η 24 q kc ≤
      ∑ t ∈ surfaceCubes d q O, drawCubePrice hp K U a τ ς ζ η kc hf hi t := by
  let s := primary hp U a τ (embed_unit hf) hi
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hr := zero_lt_one.trans_le H.hR
  have hwr : 1 ≤ 10*w*R := by nlinarith only [H.hw,H.hR]
  have hz : 4*ζ ≤ 10*w := by linarith only [H.narrow,H.hw]
  have hc := primary_cell hp a τ (embed_unit hf) hi
  have he := CrudeApply.exterior hp U a
  have hpart := partition hp a.2 hL (boxes U a)
  have hstrip := CrudeApply.Strip.strip_average hq hd hr hwr hz hloc s hc he
    hl hpart H.divides H.hς H.small hτ
  rw [integral_const_mul] at hstrip
  unfold sideBudget
  refine (add_le_add hstrip le_rfl).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [CrudeApply.Strip.qCube_eq s hc he kc hl hpart H.divides H.hς H.small ζ R q t]
  rfl

end WeakExchange.FullCharge
