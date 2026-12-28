-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellCoverage
import Mathlib

/-! # Absorbing the regular and near-hot cell counts in the surface area -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

variable {L q : ℕ} [NeZero L] {R w η : ℝ} {I O H : Region .d3 L}

/-- Collect the hot- and cold-cube base prices separately. -/
theorem budget_split (R w : ℝ) (q : ℕ) {O H : Region .d3 L}
    (hH : H ⊆ surfaceCubes .d3 q O) (B V Z : Sites .d3 L → ℝ) (c b : ℝ) :
    let T := surfaceCubes .d3 q O
    let A := ((q:ℝ)/R)^2
    cellBudget R w q O H B V Z c b =
      (c*A*H.card + c/w*A*(T \ H).card) + b*(∑ z ∈ T \ H, B z) +
        c*(∑ z ∈ T, V z) + c*(∑ z ∈ T, Z z) := by
  intro T A
  let f (z) := if z ∈ H then c*A else b*B z + c/w*A
  have h₁ : (∑ z ∈ H, f z) = c*A*H.card := by
    rw [Finset.sum_congr rfl (g := fun _ => c*A)
      (fun z hz => show f z = c*A from ite_eq_left hz),Finset.sum_const,nsmul_eq_mul,mul_comm]
  have h₂ : (∑ z ∈ T \ H, f z) = b*(∑ z ∈ T \ H, B z) + c/w*A*(T \ H).card := by
    have he (z) (hz : z ∈ T \ H) : f z = b*B z+c/w*A := ite_eq_right (Finset.mem_sdiff.mp hz).2
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,mul_comm (((T \ H).card):ℝ)]
  change (∑ z ∈ T, (f z + c*V z + c*Z z)) = _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h₃ : (∑ z ∈ T \ H, f z) + (∑ z ∈ H, f z) = ∑ z ∈ T, f z :=
    Finset.sum_sdiff hH
  rw [← h₃,h₁,h₂]
  ring

def countFactor := 10 * (activeCellsConst .d3 + nearHotCellsConst .d3)
lemma countFactor_pos : 0 < countFactor := by
  have := activeCellsConst_pos .d3
  have := nearHotCellsConst_pos .d3
  unfold countFactor
  positivity

set_option maxHeartbeats 650000 in
lemma active_count (K : Cells .d3 L R w) (hq : 0 < q) (hd : q ∣ L)
    (h2q : 2*q < L) (hR : 2 ≤ R) (hw : 1 ≤ w) (h21 : 21*w*R ≤ q)
    (hi : I.Nonempty) (hloc : localized R w q O I)
    (hp : ∀ z : Sites .d3 L, ∀ j, ((planes .d3 I (cube q z) j).card:ℝ) ≤ 10) :
    ((activeBoxes K I).card:ℝ) ≤ activeCellsConst .d3 * 10 * (((q:ℝ)/R)/w)^2 *
      (surfaceCubes .d3 q O).card := by
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have h6 : 6*w*R ≤ q := by linarith [mul_pos hw' hr]
  have hh := active_pay K hq hd hr hw' hi hloc (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  let M := activeCellsConst .d3 * 10 * (((q:ℝ)/R)/w)^2
  have h (z : Sites .d3 L) : ((cubeActiveCells K q I z).card:ℝ) ≤ M := by
    exact card_activeCells_cube_le hq (by omega) h2q hR hw h6 K hp z
  refine hh.trans (le_trans (Finset.sum_le_sum (fun z _ => h z)) (le_of_eq ?_))
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]


private lemma counts_real {u v X Y w A B t : ℝ}
    (ha : 0 ≤ u) (hb : 0 ≤ v) (hw : 1 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : X ≤ u*10*(t/w)^2*(A+B)) (hy : Y ≤ v*10*(t/w)^2*A) :
    w*X + w^2*Y ≤ 10*(u+v)*(t^2*A+t^2/w*B) := by
  have hp := zero_lt_one.trans_le hw
  have hv : 0 ≤ v*(t^2/w)*B := by positivity
  have hu : u*(t^2/w)*A ≤ u*t^2*A := by
    have h := div_le_self (sq_nonneg t) hw
    gcongr
  calc
    _ ≤ w*(u*10*(t/w)^2*(A+B)) + w^2*(v*10*(t/w)^2*A) := by gcongr
    _ = 10*(u*(t^2/w)*A + u*(t^2/w)*B + v*t^2*A) := by field_simp
    _ ≤ _ := by linarith only [hu,hv]

theorem charge_counts (K : Cells .d3 L R w) (hq : 0 < q) (hd : q ∣ L)
    (h2q : 2*q < L) (hR : 2 ≤ R) (hw : 1 ≤ w) (h21 : 21*w*R ≤ q)
    (hi : I.Nonempty) (hloc : localized R w q O I) (hH : H ⊆ surfaceCubes .d3 q O)
    (hp : ∀ z : Sites .d3 L, ∀ j, ((planes .d3 I (cube q z) j).card:ℝ) ≤ 10) :
    let A := ((q:ℝ)/R)^2
    w*(activeBoxes K I).card + w^2*(nearHotCells K q I H).card ≤
      countFactor*(A*H.card + A/w*(surfaceCubes .d3 q O \ H).card) := by
  intro A
  have hx := active_count K hq hd h2q hR hw h21 hi hloc hp
  have hy := card_nearHotCells_le hq (by omega) h2q hR hw h21 K hp H
  have he : ((surfaceCubes .d3 q O).card:ℝ) =
      (H.card:ℝ) + ((surfaceCubes .d3 q O \ H).card:ℝ) := by
    rw [add_comm,← Nat.cast_add,Finset.card_sdiff_add_card_eq_card hH]
  rw [he] at hx
  exact counts_real (activeCellsConst_pos .d3).le (nearHotCellsConst_pos .d3).le hw
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx hy

end WeakExchange.TruncatedPair
