-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVLocal
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude.BV

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
open JointState
variable {L q m l T : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}
  {K : Cells .d3 L R w} {S O : Region .d3 L} {g : Wave .d3 L} {z : Sites .d3 L}

/-- The complete measurement preserves the occupation of each tiled
region. All terms in the deterministic inequality use this same measure. -/
theorem partition_account (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (K : Cells .d3 L R w) (hr : 0 < R) (hw : 8 ≤ w) (hη : 0 ≤ η)
    {Y : Region .d3 L} (htile : (K.inside Y).biUnion K.box = Y)
    (hg : nsq g = 1) (u : Part L m l) :
    let M := setup hp hτ g u
    occupation .d3 Y g + rhoStarConst .d3 * emptyTotal M K η Y ≤
      (rhoStarConst .d3 + η) * vol .d3 R Y + badTotal M K η Y := by
  intro M
  let ρ := rhoStarConst .d3
  let C := (ρ + η) * vol .d3 R Y
  have hs : (∫ σ, M.fullWeight σ * (M.fullPair σ).localTrace Y ∂M.fullMeasure) =
      occupation .d3 Y g :=
    (readCells_fullMeasure_localTrace (partReadCells hp u) hτ (waveAmp g) Y).trans
      (waveAmp_occupation Y g)
  have hm : (∫ σ, M.fullWeight σ ∂M.fullMeasure) = 1 :=
    M.integral_fullWeight.2.trans ((waveAmp_norm_sq g).trans hg)
  have ht := integrable_fullWeight_mul_localTrace M Y
  have he := (integrable_fullWeight_mul_rawEmptyVolume M hr K η Y).const_mul ρ
  have hv := M.integral_fullWeight.1.mul_const C
  have hb := integrable_fullWeight_mul_rawBadCharge M K η Y
  have h := integral_mono (ht.add he) (hv.add hb) (by
    intro σ
    simp only [Pi.add_apply]
    have hσ := mul_le_mul_of_nonneg_left
      (local_account K hr hw hη htile (M.fullPair σ) (M.fullPair_Ω σ) (M.fullOmega σ.1))
      (M.fullWeight_nonneg σ)
    rw [mul_add, mul_left_comm (M.fullWeight σ) (rhoStarConst .d3), mul_add] at hσ
    exact hσ)
  rw [integral_add' ht he, integral_add' hv hb, hs, integral_const_mul,
    integral_mul_const, hm, one_mul] at h
  exact h

lemma average_account {X : Type} [Fintype X] [Nonempty X]
    {n ρ C : ℝ} {E B : X → ℝ} (h : ∀ x, n + ρ * E x ≤ C + B x) :
    n + ρ * ((∑ x, E x) / (Fintype.card X:ℝ)) ≤ C + (∑ x, B x) / (Fintype.card X:ℝ) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at hh
  have hn : (0:ℝ) < Fintype.card X := by positivity
  field_simp
  linarith only [hh]

/-- Exact occupation budget on the enlarged cube after averaging both
smooth readings and jittered partitions. No cube classification is assumed. -/
theorem smooth_account (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1) (z : Sites .d3 L) :
    let Y := enlarged .d3 L q z
    occupation .d3 Y g + rhoStarConst .d3 * smoothPartEmpty hp hτ q K η g z ≤
      (rhoStarConst .d3 + 2*η) * vol .d3 R Y + smoothPartBeta hp hτ q K η g z := by
  intro Y
  exact average_account (fun u => partition_account hp hτ K hr hw (by positivity : 0 ≤ 2*η)
    (tile_enlarged K hk hoff D.divides z) hg u)

end WeakExchange.SecondCrude.BV
