-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVEmpty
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

variable {b J : ℝ}

lemma surfaceMean_affine {E B : Sites .d3 L → ℝ} {ρ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ surfaceCubes .d3 q O, ρ * E z ≤ C + B z) :
    ρ * surfaceMean q O E ≤ C + surfaceMean q O B := by
  by_cases he : surfaceCubes .d3 q O = ∅
  · simpa [surfaceMean, he] using hC
  have hn : (0:ℝ) < (surfaceCubes .d3 q O).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  have hh := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hh
  unfold surfaceMean
  field_simp
  linarith only [hh]

/-- The same estimate for the two surface averages in `mean_cubePrice_sum`.
Only the average bad fraction needs to be small. -/
theorem empty_surface_le (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1) (hηb : η ≤ b * rhoStarConst .d3 / 2)
    (hn : (1-8*b) * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) - 1 <
      occupation .d3 Finset.univ g)
    (hV : 1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (hb : 0 < b)
    (hbad : surfaceMean q O (badFraction hp hτ q K η g) ≤ b * rhoStarConst .d3) :
    surfaceMean q O (emptyFraction hp hτ q K η g) ≤ 11*b := by
  have hρ := Sec1.rhoStarConst_pos .d3
  have h := surfaceMean_affine (O := O) (q := q)
    (E := emptyFraction hp hτ q K η g) (B := badFraction hp hτ q K η g)
    (ρ := rhoStarConst .d3) (by positivity : 0 ≤ 10*b*rhoStarConst .d3)
    (fun z hz => empty_by_bad D hp K hk hoff hr hw hτ hη hg hηb hn hV
      (Finset.mem_filter.mp hz).1)
  apply le_of_mul_le_mul_left _ hρ
  linarith only [h, hbad]

/-- The canonical count supplies the hole-number hypothesis directly. -/
theorem reference_empty_surface (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (K : Cells .d3 L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : nsq g = 1)
    (hηb : η ≤ b * rhoStarConst .d3 / 2) (hb : 0 < b)
    (hJ : 0 < J) (hRJ : R = polaronR .d3 (4/J))
    (hsec : WeakExchange.sector .d3 L (GlueAverage.count .d3 J b L) g)
    (hV : 1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (hbad : surfaceMean q O (badFraction hp hτ q K η g) ≤ b * rhoStarConst .d3) :
    surfaceMean q O (emptyFraction hp hτ q K η g) ≤ 16*b :=
  (empty_surface_le D hp K hk hoff hr hw hτ hη hg hηb
    (reference_count_lower hJ hRJ hsec hg) hV hb hbad).trans (by linarith only [hb])


end WeakExchange.SecondCrude.BV
