-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBVFixed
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

def badScale (w η : ℝ) := 240 * w * cellsTypesConst .d3 w (2*η)

def emptyScale : ℝ := 2 * 8^3 * 240

lemma badScale_nn (hw : 0 ≤ w) (hc : 0 < η) : 0 ≤ badScale w η :=
  mul_nonneg (by positivity) (cellsTypesConst_pos .d3 hw (by positivity)).le

lemma shell_calc {s n b e : ℝ} (hs : 0 < s) (h : w^3 * n ≤ 8^3 * e) :
    w^2 * (240*w/s * (2*n + cellsTypesConst .d3 w (2*η)*b)) ≤
      emptyScale / s * e + w^2 * badScale w η / s * b := by
  unfold emptyScale badScale
  field_simp
  linarith only [h]

/-- Average over the common shift for one fixed jittered partition. The
empty term gains one inverse width on converting cell count to volume. -/
theorem mean_shift (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners .d3 L q) (hz : z ∈ corners .d3 L q)
    (K : Cells .d3 L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst .d3)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 .d3 w η')
    (hg : nsq g = 1) (u : Part L m l) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let M := setup hp hτ g u
    let Y := enlarged .d3 L q z
    let s := (q:ℝ)/R
    ∀ hi : ∀ a : Sample L q m l, (region T O a).Nonempty,
      (law hq).mean (fun v => read hp T O τ hg hi (bad K η' q z) (v,u)) ≤
        badScale w η / s * badTotal M K (2*η) Y ∧
      (law hq).mean (fun v => read hp T O τ hg hi (empty K η' q z) (v,u)) ≤
        emptyScale / s * emptyTotal M K (2*η) Y +
          w^2 * badScale w η / s * badTotal M K (2*η) Y := by
  intro O T M Y s hi
  have hr : 0 < R := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hwr : 0 ≤ w*R := by positivity
  have hqR := (le_div_iff₀ hr).mp hs
  have hqL : (q:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos L) D.divides)
  have hL : 80*w*R ≤ (L:ℝ) := by linarith
  have h40 : 40*w*R ≤ (q:ℝ) := by linarith
  have hk : K.k ≤ q := Nat.cast_le.mp (K.size.2.trans (by linarith))
  have hs0 : 0 < s := by unfold s; linarith
  obtain ⟨ht,htq,hT,_⟩ := gap_bounds hR hw hl hs
  have hper (v : Shifts q) := per_draw hp K hw1 hR hL h40 hτ ha hb hc he hg hi (v,u)
    (thick D hp (by omega) htq hS (v,u)) z
  let c := cellsTypesConst .d3 w (2*η)
  have hn : 0 ≤ c := (cellsTypesConst_pos .d3 hw0 (by linarith : 0 < 2*η)).le
  have hact := active_mean hq D hp hr hw1 hl hT hk hS hz u
  constructor
  · refine ((law hq).mean_le fun v _ => (hper v).1).trans ?_
    dsimp only
    rw [Law.mean_scale]
    refine (mul_le_mul_of_nonneg_left (hact (badCell M K (2*η)) (bad_nn M K (2*η))
      (fun v => hi (v,u))) hn).trans_eq ?_
    rw [bad_sum]
    unfold badScale c s Y
    ring
  · refine ((law hq).mean_le fun v _ => (hper v).2).trans ?_
    dsimp only
    rw [Law.mean_scale]
    let F := fun x => 2 * emptyCell M K (2*η) x + c * badCell M K (2*η) x
    have hf : ∀ x, 0 ≤ F x := fun x => add_nonneg
      (mul_nonneg zero_le_two (empty_nn M K (2*η) x)) (mul_nonneg hn (bad_nn M K (2*η) x))
    refine (mul_le_mul_of_nonneg_left (hact F hf (fun v => hi (v,u))) (sq_nonneg w)).trans ?_
    simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum, bad_sum]
    exact shell_calc hs0 (empty_sum M K (2*η) hr hw0 Y)

end WeakExchange.SecondCrude.BV
