-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellCounts
import Mathlib

/-! # The aggregate contribution of each type of cell -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

variable {L q : ℕ} [NeZero L] {R w η : ℝ} {I O H : Region .d3 L}

def totalFactor (a : ℝ) := max 24 (max (HotNearQ.hotNearFactorConst .d3) (max a (a*countFactor)))

private lemma total_arith {a b t h k A V Z B v z m P : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hw : 0 < w) (hv : v ≤ V) (hz : z ≤ Z) (hB : m ≤ B)
    (hv₀ : 0 ≤ v) (hz₀ : 0 ≤ z)
    (hcnt : A ≤ countFactor*(t*h+t/w*k))
    (hp : P ≤ a*(A+v+z)+b*m) :
    let c := totalFactor a
    P ≤ (c*t*h+c/w*t*k)+b*B+c*V+c*Z := by
  intro c
  have hl : max a (a*countFactor) ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ha',ha''⟩ := max_le_iff.mp hl
  have hA : a*A ≤ c*t*h+c/w*t*k := by
    calc
      _ ≤ a*(countFactor*(t*h+t/w*k)) := mul_le_mul_of_nonneg_left hcnt ha
      _ = a*countFactor*(t*h+t/w*k) := by rw [mul_assoc]
      _ ≤ c*(t*h+t/w*k) := mul_le_mul_of_nonneg_right ha'' (by positivity)
      _ = _ := by ring
  have hc := ha.trans ha'
  linarith only [hp,hA,mul_le_mul_of_nonneg_left hB hb,
    mul_le_mul ha' hv hv₀ hc,mul_le_mul ha' hz hz₀ hc]

/-- The sum of local costs suffices with a universal coefficient a for
the counts and geometrical exceptions. Only the bad cells reached from
a cold cube have the parameter-dependent coefficient b. -/
theorem pay_total (K : Cells .d3 L R w) (p : Pair .d3 L)
    (hq : 0 < q) (hd : q ∣ L) (h2q : 2*q < L)
    (hR : 2 ≤ R) (hw : 1 ≤ w) (h21 : 21*w*R ≤ q)
    (hi : I.Nonempty) (hloc : localized R w q O I) (hH : H ⊆ surfaceCubes .d3 q O)
    (hp : ∀ z : Sites .d3 L, ∀ j, ((planes .d3 I (cube q z) j).card:ℝ) ≤ 10)
    (v : Sites .d3 L → Fin 3 → ℝ) (i : SpinGrid.Index w)
    {a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprice : P ≤ a*(w*(activeBoxes K I).card + w^2*(nearHotCells K q I H).card +
        (∑ z ∈ activeBoxes K I, emptyCell K η p z) +
        (∑ z ∈ activeBoxes K I, oppositeCell w v i z)) +
      b*(∑ z ∈ coldBoxes K q O I H, badCell K η p z)) :
    cellBudget R w q O H (badCost K η q p I) (emptyCost K η q p I)
        (directionCost K q (fun _ => v) i I) (totalFactor a) b ≥ P := by
  have hr : 0 < R := by linarith
  have hw' := zero_lt_one.trans_le hw
  have hv : ∑ z ∈ activeBoxes K I, emptyCell K η p z ≤
      ∑ u ∈ surfaceCubes .d3 q O, emptyCost K η q p I u :=
    active_pay K hq hd hr hw' hi hloc _ (emptyCell_nonneg K η p)
  have hz := opposite_pay K hq hd hr hw' hi hloc v i
  have hcnt := charge_counts K hq hd h2q hR hw h21 hi hloc hH hp
  rw [budget_split _ _ _ hH]
  exact total_arith ha hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) (sq_nonneg _) hw'
    hv hz (bad_pay K η p q O I H)
    (Finset.sum_nonneg fun z _ => emptyCell_nonneg K η p z)
    (Finset.sum_nonneg fun z _ => oppositeCell_nonneg hw'.le v i z) hcnt hprice

end WeakExchange.TruncatedPair
