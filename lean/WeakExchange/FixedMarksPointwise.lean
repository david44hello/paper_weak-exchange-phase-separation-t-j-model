-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedTests
public import WeakExchange.WallCorrelation
import Mathlib

/-! # Pointwise and hole-sector decomposition of the marked-site sum at any shift -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedMarks

open WeakExchange.Outside WeakExchange.FixedShift WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open HubbardTexture (T3 ee Marked DropB WeakB Flipped Isolated flip_number)
open MeasureTheory Classical
open scoped BigOperators

section Pointwise

private lemma sqn_smul_real {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℝ) (Ψ : Cfg V → ℂ) :
    sqn ((r : ℂ) • Ψ) = r ^ 2 * sqn Ψ := by
  unfold sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Pi.smul_apply, mul_pow]

private lemma pairE_smul_real {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℝ) (p q : V) (Ψ : Cfg V → ℂ) :
    HubbardDoping.Spin.pairE p q ((r : ℂ) • Ψ) = r ^ 2 * HubbardDoping.Spin.pairE p q Ψ := by
  unfold HubbardDoping.Spin.pairE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he : ((r : ℂ) • Ψ) τ - ((r : ℂ) • Ψ) (swapCfg p q τ) =
      (r : ℂ) * (Ψ τ - Ψ (swapCfg p q τ)) := by
    simp [Pi.smul_apply, mul_sub]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma sitePairs_smul_real {d L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (Tor d L)) (x y : Tor d L) (r : ℝ) (Ψ : Cfg (Tor d L) → ℂ) :
    sitePairs l Y x y ((r : ℂ) • Ψ) = r ^ 2 * sitePairs l Y x y Ψ := by
  unfold sitePairs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Body.Near (4 * l) x q
  · rw [ite_eq_left h, ite_eq_left h]
    exact pairE_smul_real r y q Ψ
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private lemma nearPairs_smul_real {d L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (Tor d L)) (x : Tor d L) (r : ℝ) (Ψ : Cfg (Tor d L) → ℂ) :
    nearPairs l Y x ((r : ℂ) • Ψ) = r ^ 2 * nearPairs l Y x Ψ := by
  unfold nearPairs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : Body.Near (4 * l) x p
  · rw [ite_eq_left h, ite_eq_left h]
    exact sitePairs_smul_real l Y x p r Ψ
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private lemma pairE_nonneg' {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V) (Ψ : Cfg V → ℂ) :
    0 ≤ HubbardDoping.Spin.pairE p q Ψ := by
  unfold HubbardDoping.Spin.pairE
  exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

private lemma sitePairs_nonneg' {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T3 L)) (x y : T3 L) (Ψ : Cfg (T3 L) → ℂ) :
    0 ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact pairE_nonneg' y q Ψ
  · exact le_rfl

private lemma nearPairs_nonneg' {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T3 L)) (x : T3 L) (Ψ : Cfg (T3 L) → ℂ) :
    0 ≤ nearPairs l Y x Ψ := by
  unfold nearPairs
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact sitePairs_nonneg' l Y x p Ψ
  · exact le_rfl

private lemma integral_le_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (hG : Integrable G μ) (hFG : ∀ ω, F ω ≤ G ω) :
    (∫ ω, F ω ∂μ) ≤ ∫ ω, G ω ∂μ := by
  by_cases hi : Integrable F μ
  · exact MeasureTheory.integral_mono hi hG hFG
  · rw [MeasureTheory.integral_undef hi]
    exact MeasureTheory.integral_nonneg fun ω => (hF ω).trans (hFG ω)

private lemma one_cell_moment
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (hΨ : Dummy X Ψ) (i : ι) :
    Integrable (fun ω : ι → Label V =>
      ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) (allMeasure V ι) ∧
    (∫ ω : ι → Label V,
      ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι) ≤
      2 / ((cellSites cell X i).card : ℝ) *
        ∑ p ∈ cellSites cell X i, ∑ q ∈ (cellSites cell X i).erase p,
          HubbardDoping.Spin.pairE p q Ψ := by
  let f : Finset V → (ι → Label V) → ℝ := fun B ω =>
    if (ω i).2 = B then ‖ampl cell X ω Ψ‖ ^ 2 else 0
  let g : Finset V → Label V → ℝ := fun B p =>
    if p.2 = B then
      partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ
    else 0
  have hset (B : Finset V) : MeasurableSet {p : Label V | p.2 = B} :=
    measurable_snd (show MeasurableSet {B' : Finset V | B' = B} from by trivial)
  have hf (B : Finset V) :
      Integrable (f B) (allMeasure V ι) ∧
      (∫ ω, f B ω ∂allMeasure V ι) = ∫ p, g B p ∂labelMeasure V :=
    integral_one_cell cell X Ψ hΨ i (fun p => p.2 = B) (hset B)
  have hg (B : Finset V) : Integrable (g B) (labelMeasure V) := by
    have hi := ((integrable_partNorm_cellVec (cellSites cell X i) Ψ).2).indicator (hset B)
    refine hi.congr ?_
    filter_upwards [] with p
    by_cases hp : p.2 = B <;> simp [Set.indicator, g, hp]
  have hω : (fun ω : ι → Label V => ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) =
      (fun ω => ∑ B : Finset V, (B.card : ℝ) * f B ω) := by
    funext ω; simp [f, mul_ite]
  have hp : (fun p : Label V => (p.2.card : ℝ) *
        partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ) =
      (fun p => ∑ B : Finset V, (B.card : ℝ) * g B p) := by
    funext p; simp [g, mul_ite]
  refine ⟨?_, ?_⟩
  · rw [hω]
    exact integrable_finsetSum _ fun B _ => (hf B).1.const_mul (B.card : ℝ)
  · have heq : (∫ ω : ι → Label V,
        ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι) =
        ∫ p : Label V, (p.2.card : ℝ) *
          partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ
          ∂labelMeasure V := by
      rw [hω, hp,
        integral_finsetSum _ (fun B _ => (hf B).1.const_mul (B.card : ℝ)),
        integral_finsetSum _ (fun B _ => (hg B).const_mul (B.card : ℝ))]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [integral_const_mul, integral_const_mul, (hf B).2]
    rw [heq]
    exact (flip_number (cellSites cell X i) Ψ).2

private lemma one_cell_tail
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (hΨ : Dummy X Ψ) (i : ι) (t : ℝ) (ht : 0 < t) :
    (∫ ω : ι → Label V,
      (if t < ((ω i).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure V ι) ≤
      (1 / t) * (2 / ((cellSites cell X i).card : ℝ) *
        ∑ p ∈ cellSites cell X i, ∑ q ∈ (cellSites cell X i).erase p,
          HubbardDoping.Spin.pairE p q Ψ) := by
  obtain ⟨hi, hb⟩ := one_cell_moment cell X Ψ hΨ i
  have hdom (ω : ι → Label V) :
      (if t < ((ω i).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ≤
        (1 / t) * (((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) := by
    by_cases htm : t < ((ω i).2.card : ℝ)
    · rw [ite_eq_left htm]
      have hr : 1 ≤ ((ω i).2.card : ℝ) / t := (le_div_iff₀ ht).mpr (by simpa using htm.le)
      calc
        ‖ampl cell X ω Ψ‖ ^ 2 = 1 * ‖ampl cell X ω Ψ‖ ^ 2 := (one_mul _).symm
        _ ≤ (((ω i).2.card : ℝ) / t) * ‖ampl cell X ω Ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hr (sq_nonneg _)
        _ = (1 / t) * (((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) := by ring
    · rw [ite_eq_right htm]
      positivity
  calc
    _ ≤ ∫ ω : ι → Label V,
        (1 / t) * (((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) ∂allMeasure V ι :=
      integral_le_of_nonneg_le _ _ _ (fun ω => by split_ifs <;> positivity)
        (hi.const_mul (1 / t)) hdom
    _ = (1 / t) * ∫ ω : ι → Label V,
        ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι := by
      rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private lemma drop_split {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L)
    (h : DropB κ l v Y ω a x) :
    droppedBond l v κ ω Y a x ∨
      (weakBond l v κ ω Y a x ∧
        (κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v x)).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v (x + Pi.single a 1))).2.card : ℝ))) := by
  by_cases hw : weakBond l v κ ω Y a x
  · right
    refine ⟨hw, ?_⟩
    by_cases hx : κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v x)).2.card : ℝ)
    · exact Or.inl hx
    · right
      by_contra hy
      apply h.2
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, le_of_not_gt hx, le_of_not_gt hy,
        hw.2.2.2.2.2.2⟩
  · exact Or.inl ⟨h.1, hw⟩

private lemma marked_split {L : ℕ} [NeZero L]
    (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (x : T3 L)
    (h : Marked b κ l v Y ω x) :
    (∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1)) ∨
    ∃ a,
      (weakBond l v κ ω Y a x ∧
        (κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v x)).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v (x + Pi.single a 1))).2.card : ℝ))) ∨
      (weakBond l v κ ω Y a (x - Pi.single a 1) ∧
        (κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v (x - Pi.single a 1))).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v x)).2.card : ℝ))) := by
  rcases h.2 with ⟨a, ha | ha⟩
  · rcases drop_split κ l v Y ω a x ha.1 with hd | hw
    · exact Or.inl ⟨a, Or.inl hd⟩
    · exact Or.inr ⟨a, Or.inl hw⟩
  · rcases drop_split κ l v Y ω a (x - Pi.single a 1) ha.1 with hd | hw
    · exact Or.inl ⟨a, Or.inr hd⟩
    · refine Or.inr ⟨a, Or.inr ?_⟩
      simpa only [sub_add_cancel] using hw

private lemma sum_le_nearPairs' {L : ℕ} [NeZero L]
    (l : ℕ) (Y S : Finset (T3 L)) (x : T3 L) (Ψ : Cfg (T3 L) → ℂ)
    (hS : ∀ q ∈ S, q ∉ insert x Y ∧ Body.Near (4 * l) x q) :
    (∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ) ≤ nearPairs l Y x Ψ := by
  have hinner (p : T3 L) (hp : p ∈ S) :
      (∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ) ≤ sitePairs l Y x p Ψ := by
    calc
      _ = ∑ q ∈ S.erase p,
          if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Body.Near (4 * l) x q then
            HubbardDoping.Spin.pairE p q Ψ else 0 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
        rw [ite_eq_left ⟨Ne.symm (Finset.mem_erase.mp hq).1, (hS p hp).1, (hS q hqS).1, (hS q hqS).2⟩]
      _ ≤ ∑ q : T3 L,
          if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Body.Near (4 * l) x q then
            HubbardDoping.Spin.pairE p q Ψ else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by
          split_ifs
          · exact pairE_nonneg' p q Ψ
          · exact le_rfl
      _ = sitePairs l Y x p Ψ := rfl
  calc
    _ ≤ ∑ p ∈ S, sitePairs l Y x p Ψ := Finset.sum_le_sum hinner
    _ = ∑ p ∈ S, if Body.Near (4 * l) x p then sitePairs l Y x p Ψ else 0 :=
      Finset.sum_congr rfl fun p hp => (ite_eq_left (hS p hp).2).symm
    _ ≤ ∑ p : T3 L, if Body.Near (4 * l) x p then sitePairs l Y x p Ψ else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => by
        split_ifs
        · exact sitePairs_nonneg' l Y x p Ψ
        · exact le_rfl
    _ = nearPairs l Y x Ψ := rfl

private lemma near_neighbor_cell {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v : T3 L)
    (a : Fin 3) (x y q : T3 L)
    (hy : y = x ∨ y = x + Pi.single a 1 ∨ y = x - Pi.single a 1)
    (hq : Body.cellIdx l v q = Body.cellIdx l v y) :
    Body.Near (4 * l) x q := by
  obtain ⟨u, hu, hqu⟩ := near_of_same_cell l hl hL v y q hq.symm
  rcases hy with rfl | rfl | rfl
  · exact ⟨u, fun j => (hu j).trans (by omega), hqu⟩
  · let w : Fin 3 → ℤ := fun j => u j + if j = a then 1 else 0
    refine ⟨w, fun j => ?_, ?_⟩
    · have hj := abs_le.mp (hu j)
      dsimp only [w]
      apply abs_le.mpr
      by_cases hja : j = a
      · subst hja; simp only [↓reduceIte]; omega
      · simp only [hja, ↓reduceIte]; omega
    · have hw : (fun j => (w j : ZMod L)) = (Pi.single a 1 : T3 L) + (fun j => (u j : ZMod L)) := by
        funext j
        by_cases hj : j = a
        · subst j; simp [w]; ring
        · simp [w, hj]
      rw [hqu, hw]; abel
  · let w : Fin 3 → ℤ := fun j => u j - if j = a then 1 else 0
    refine ⟨w, fun j => ?_, ?_⟩
    · have hj := abs_le.mp (hu j)
      dsimp only [w]
      apply abs_le.mpr
      by_cases hja : j = a
      · subst hja; simp only [↓reduceIte]; omega
      · simp only [hja, ↓reduceIte]; omega
    · have hw : (fun j => (w j : ZMod L)) = -(Pi.single a 1 : T3 L) + (fun j => (u j : ZMod L)) := by
        funext j
        by_cases hj : j = a
        · subst j; simp [w]; ring
        · simp [w, hj]
      rw [hqu, hw]; abel

private lemma cell_card_half {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 5 ≤ l) (hL : l ≤ L)
    (v : T3 L) (Y : Finset (T3 L)) (x y : T3 L)
    (hY : ∀ z ∈ Y, Body.cellIdx l v z ≠ Body.cellIdx l v y) :
    l ^ 3 ≤ 2 * (cellSites (Body.cellIdx l v) (insert x Y) (Body.cellIdx l v y)).card := by
  let S := cellSites (Body.cellIdx l v) (insert x Y) (Body.cellIdx l v y)
  have hsub : fullCell l v (Body.cellIdx l v y) ⊆ insert x S := by
    intro q hq
    have hcell : Body.cellIdx l v q = Body.cellIdx l v y := (Finset.mem_filter.mp hq).2
    by_cases hqx : q = x
    · exact Finset.mem_insert.mpr (Or.inl hqx)
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcell, ?_⟩)
      simp only [Finset.mem_insert, not_or]
      exact ⟨hqx, fun hqY => hY q hqY hcell⟩
  have hcard : (fullCell l v (Body.cellIdx l v y)).card ≤ S.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le x S)
  have hfull : l ^ 3 ≤ (fullCell l v (Body.cellIdx l v y)).card :=
    (card_fullCell l (by omega) hL v y).1
  have hlcube : 5 ≤ l ^ 3 := by
    have hll : 1 ≤ l * l := by nlinarith
    have hmul := Nat.mul_le_mul_left l hll
    nlinarith
  change l ^ 3 ≤ 2 * S.card
  omega

private lemma oldweak_cell_tail {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x y : T3 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ)
    (hg : IsHoleFamily Y g)
    (hx : x = z ∨ x = z + Pi.single a 1)
    (hy : y = z ∨ y = z + Pi.single a 1)
    (hw : ∃ η : T3 L → Label (T3 L), weakBond l v κ η Y a z) :
    (∫ ω : T3 L → Label (T3 L),
      (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v y)).2.card : ℝ) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
      4 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x) := by
  obtain ⟨η, hη⟩ := hw
  have hY : ∀ w ∈ Y, Body.cellIdx l v w ≠ Body.cellIdx l v y := by
    intro w hw'
    rcases hy with rfl | rfl
    · exact (hη.2.2.2.1 w hw').1
    · exact (hη.2.2.2.1 w hw').2
  have hxy : y = x ∨ y = x + Pi.single a 1 ∨ y = x - Pi.single a 1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl rfl
  let S := cellSites (Body.cellIdx l v) (insert x Y) (Body.cellIdx l v y)
  have hsize : l ^ 3 ≤ 2 * S.card := cell_card_half l hl hL v Y x y hY
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hsizeR : (l : ℝ) ^ 3 ≤ 2 * (S.card : ℝ) := by exact_mod_cast hsize
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have hp := pow_pos hlpos 3
    linarith
  have hcoef : 2 / (S.card : ℝ) ≤ 4 / (l : ℝ) ^ 3 :=
    (div_le_div_iff₀ hSpos (pow_pos hlpos 3)).mpr (by nlinarith)
  have hpairs : (∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q (g x)) ≤
      nearPairs l Y x (g x) :=
    sum_le_nearPairs' l Y S x (g x) fun q hq =>
      ⟨(Finset.mem_filter.mp hq).2.2,
        near_neighbor_cell l (by omega) hL v a x y q hxy (Finset.mem_filter.mp hq).2.1⟩
  have hpairs0 : 0 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q (g x) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => pairE_nonneg' p q (g x)
  calc
    _ ≤ (1 / (κ ^ 2 * (l : ℝ) ^ 2)) *
        (2 / (S.card : ℝ) *
          ∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q (g x)) :=
      one_cell_tail (Body.cellIdx l v) (insert x Y) (g x) (hg.2 x) (Body.cellIdx l v y)
        (κ ^ 2 * (l : ℝ) ^ 2) (by positivity)
    _ ≤ (1 / (κ ^ 2 * (l : ℝ) ^ 2)) * (4 / (l : ℝ) ^ 3 * nearPairs l Y x (g x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcoef hpairs hpairs0 (by positivity)) (by positivity)
    _ = _ := by
      field_simp [ne_of_gt hκ, ne_of_gt hlpos]

private lemma tail_integrable {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (x i : T3 L) (t : ℝ) :
    Integrable (fun ω : T3 L → Label (T3 L) =>
      if t < ((ω i).2.card : ℝ) then ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) := by
  have h := (integral_ampl (Body.cellIdx l v) (insert x Y) (g x) (hg.2 x)).1
  have hc : Measurable (fun B : Finset (T3 L) => (B.card : ℝ)) := fun _ _ => trivial
  have hm : Measurable (fun ω : T3 L → Label (T3 L) => ((ω i).2.card : ℝ)) :=
    hc.comp (measurable_snd.comp (measurable_pi_apply i))
  have hs : MeasurableSet {ω : T3 L → Label (T3 L) | t < ((ω i).2.card : ℝ)} :=
    measurableSet_lt measurable_const hm
  refine (h.indicator hs).congr (ae_of_all _ fun ω => ?_)
  by_cases hω : t < ((ω i).2.card : ℝ)
  · rw [Set.indicator_of_mem (show ω ∈ {ω : T3 L → Label (T3 L) | t < ((ω i).2.card : ℝ)} from hω)]
    exact (ite_eq_left hω).symm
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : T3 L → Label (T3 L) | t < ((ω i).2.card : ℝ)} from hω)]
    exact (ite_eq_right hω).symm

private def wallTail {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x : T3 L) (ω : T3 L → Label (T3 L)) : ℝ :=
  if ∃ η : T3 L → Label (T3 L), weakBond l v κ η Y a z then
    (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v z)).2.card : ℝ) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
    (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v (z + Pi.single a 1))).2.card : ℝ) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0)
  else 0

private lemma wallTail_nonneg {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x : T3 L) (ω : T3 L → Label (T3 L)) :
    0 ≤ wallTail l κ v Y g a z x ω := by
  unfold wallTail
  split_ifs <;> positivity

private lemma wallTail_bound {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (z x : T3 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hg : IsHoleFamily Y g)
    (hx : x = z ∨ x = z + Pi.single a 1) :
    Integrable (wallTail l κ v Y g a z x) (allMeasure _ _) ∧
    (∫ ω, wallTail l κ v Y g a z x ω ∂allMeasure _ _) ≤
      if Body.cellIdx l v z = Body.cellIdx l v (z + Pi.single a 1) then 0 else
        8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x) := by
  have hn := nearPairs_nonneg' l Y x (g x)
  have hpos : 0 ≤ 8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x) := by positivity
  by_cases hw : ∃ η : T3 L → Label (T3 L), weakBond l v κ η Y a z
  · have e : wallTail l κ v Y g a z x = fun ω =>
        (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v z)).2.card : ℝ) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
        (if κ ^ 2 * (l : ℝ) ^ 2 < ((ω (Body.cellIdx l v (z + Pi.single a 1))).2.card : ℝ) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) := by
      funext ω; unfold wallTail; exact ite_eq_left hw
    have i1 := tail_integrable l v Y g hg x (Body.cellIdx l v z) (κ ^ 2 * (l : ℝ) ^ 2)
    have i2 := tail_integrable l v Y g hg x (Body.cellIdx l v (z + Pi.single a 1)) (κ ^ 2 * (l : ℝ) ^ 2)
    have b1 := oldweak_cell_tail l κ v Y g a z x z hl hL hκ hg hx (Or.inl rfl) hw
    have b2 := oldweak_cell_tail l κ v Y g a z x (z + Pi.single a 1) hl hL hκ hg hx (Or.inr rfl) hw
    obtain ⟨η, hη⟩ := hw
    rw [e, ite_eq_right hη.1]
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2]
    exact (add_le_add b1 b2).trans (le_of_eq (by ring))
  · have e : wallTail l κ v Y g a z x = fun _ => 0 := by
      funext ω; unfold wallTail; exact ite_eq_right hw
    rw [e]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    split_ifs
    · exact le_rfl
    · exact hpos

/-- Pointwise bound on the marked-site integral for a single `(Y, x)` at any fixed shift `v`. -/
theorem marked_point_le {L : ℕ} [NeZero L] (b l : ℕ) (κ : ℝ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (x : T3 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hg : IsHoleFamily Y g)
    (hi : Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _)) :
    (∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
      (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) +
      ∑ a : Fin 3,
        ((if Body.cellIdx l v x = Body.cellIdx l v (x + Pi.single a 1) then 0 else
            8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x)) +
         (if Body.cellIdx l v (x - Pi.single a 1) = Body.cellIdx l v (x - Pi.single a 1 + Pi.single a 1) then 0 else
            8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (g x))) := by
  have t1 := fun a => wallTail_bound l κ v Y g a x x hl hL hκ hg (Or.inl rfl)
  have t2 := fun a => wallTail_bound l κ v Y g a (x - Pi.single a 1) x hl hL hκ hg
    (Or.inr (sub_add_cancel x (Pi.single a 1)).symm)
  have hs : ∀ a, Integrable (fun ω => wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω)
      (allMeasure _ _) := fun a => (t1 a).1.add (t2 a).1
  have hS : Integrable (fun ω => ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω))
      (allMeasure _ _) := integrable_finsetSum _ fun a _ => hs a
  have hn : ∀ ω a, 0 ≤ wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω :=
    fun ω a => add_nonneg (wallTail_nonneg ..) (wallTail_nonneg ..)
  have hn' : ∀ ω, 0 ≤ ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω) :=
    fun ω => Finset.sum_nonneg fun a _ => hn ω a
  have hadd_int : Integrable (fun ω =>
      (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω))
      (allMeasure _ _) := hi.add hS
  calc
    _ ≤ ∫ ω, ((if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
        ∑ a, (wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω)) ∂allMeasure _ _ := by
      apply integral_le_of_nonneg_le _ _ _ (fun ω => by split_ifs <;> positivity) hadd_int
      intro ω
      have hD : 0 ≤ (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) := by split_ifs <;> positivity
      by_cases hm : Marked b κ l v Y ω x
      · rw [ite_eq_left hm]
        rcases marked_split b κ l v Y ω x hm with hd | ⟨a, ha⟩
        · rw [ite_eq_left hd]
          exact le_add_of_nonneg_right (hn' ω)
        · have hle : ‖amplAt l v Y g ω x‖ ^ 2 ≤
              wallTail l κ v Y g a x x ω + wallTail l κ v Y g a (x - Pi.single a 1) x ω := by
            rcases ha with ⟨hw, hc⟩ | ⟨hw, hc⟩
            · have h1 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ wallTail l κ v Y g a x x ω := by
                unfold wallTail
                rw [ite_eq_left ⟨ω, hw⟩]
                rcases hc with hc | hc
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
              exact h1.trans (le_add_of_nonneg_right (wallTail_nonneg ..))
            · have h1 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ wallTail l κ v Y g a (x - Pi.single a 1) x ω := by
                unfold wallTail
                rw [ite_eq_left ⟨ω, hw⟩, sub_add_cancel]
                rcases hc with hc | hc
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
                · rw [ite_eq_left hc]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
              exact h1.trans (le_add_of_nonneg_left (wallTail_nonneg ..))
          exact (hle.trans (Finset.single_le_sum (fun a _ => hn ω a) (Finset.mem_univ a))).trans
            (le_add_of_nonneg_left hD)
      · rw [ite_eq_right hm]
        exact add_nonneg hD (hn' ω)
    _ = (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - Pi.single a 1) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) +
        ∑ a, ((∫ ω, wallTail l κ v Y g a x x ω ∂allMeasure _ _) +
          ∫ ω, wallTail l κ v Y g a (x - Pi.single a 1) x ω ∂allMeasure _ _) := by
      rw [integral_add hi hS, integral_finsetSum _ fun a _ => hs a]
      congr 1
      exact Finset.sum_congr rfl fun a _ => integral_add (t1 a).1 (t2 a).1
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun a _ => add_le_add (t1 a).2 (t2 a).2)

end Pointwise

section HoleSectorSum

/-- Local singlet sum for neighbour-to-ball pairs at site `x`. -/
def siteNeighborSinglets {L : ℕ} [NeZero L] (l : ℕ) (x : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) : ℝ :=
  ∑ a : Fin Dim.d3.toNat, ∑ q ∈ thicken .d3 (4 * (l : ℝ)) {x},
    (singletIn (x + (Pi.single a 1 : Sites .d3 L)) q (fun η => η x = none) g +
     singletIn (x - (Pi.single a 1 : Sites .d3 L)) q (fun η => η x = none) g)

/-- Local singlet sum for ball-to-ball pairs at site `x`. -/
def nearBallSinglets {L : ℕ} [NeZero L] (l : ℕ) (x : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) : ℝ :=
  ∑ p ∈ thicken .d3 (4 * (l : ℝ)) {x}, ∑ q ∈ thicken .d3 (4 * (l : ℝ)) {x},
    singletIn p q (fun η => η x = none) g

/-- Indicator weight (`0`, `1`, or `2`) that site `x` touches a cell wall in direction `a`. -/
def wallTouchWt {L : ℕ} [NeZero L] (l : ℕ) (v : Sites .d3 L) (a : Fin Dim.d3.toNat)
    (x : Sites .d3 L) : ℝ :=
  (if Body.cellIdx l v x = Body.cellIdx l v (x + (Pi.single a 1 : Sites .d3 L)) then 0 else 1) +
  (if Body.cellIdx l v (x - (Pi.single a 1 : Sites .d3 L)) =
      Body.cellIdx l v (x - (Pi.single a 1 : Sites .d3 L) + (Pi.single a 1 : Sites .d3 L))
    then 0 else 1)

lemma wallTouchWt_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : Sites .d3 L)
    (a : Fin Dim.d3.toNat) (x : Sites .d3 L) : 0 ≤ wallTouchWt l v a x := by
  unfold wallTouchWt
  split_ifs <;> norm_num

private lemma sum_nearPairs_family {L : ℕ} [NeZero L] (l : ℕ)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) (x : Sites .d3 L) :
    ∑ Y : Region .d3 L, nearPairs l Y x (family g ϕ Y x) =
      ϕ x ^ 2 * nearBallSinglets l x g := by
  have hsc : ∀ Y : Region .d3 L,
      nearPairs l Y x (family g ϕ Y x) =
        ϕ x ^ 2 * nearPairs l Y x (amp (stdSign _).sgn (holeVec g) Y x) :=
    fun Y => nearPairs_smul_real l Y x (ϕ x) _
  simp_rw [hsc, ← Finset.mul_sum]
  congr 1
  unfold nearPairs nearBallSinglets
  rw [Finset.sum_comm]
  have hball : thicken .d3 (4 * (l : ℝ)) {x} =
      (Finset.univ.filter fun p : Sites .d3 L => torusMaxDist x p ≤ 4 * l) := by
    ext p
    simp only [thicken, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left, Whitney.torusMaxDist_comm p x]
    exact_mod_cast Iff.rfl
  rw [Finset.sum_congr hball (fun _ _ => rfl), Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : torusMaxDist x p ≤ 4 * l
  · have hnp : Body.Near (4 * l) x p :=
      (Wall.near_iff_torusMaxDist_le (d := .d3) (4 * l) x p).mpr hp
    simp_rw [ite_eq_left hnp, ite_eq_left hp]
    exact Wall.sum_sitePairs (d := .d3) (stdSign _) g l x p
  · have hnp : ¬Body.Near (4 * l) x p := fun h =>
      hp ((Wall.near_iff_torusMaxDist_le (d := .d3) (4 * l) x p).mp h)
    simp_rw [ite_eq_right hnp, ite_eq_right hp]
    exact Finset.sum_const_zero

private lemma sum_sitePairs_neighbors_family {L : ℕ} [NeZero L] (l : ℕ)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) (x : Sites .d3 L) :
    ∑ Y : Region .d3 L, ∑ a : Fin Dim.d3.toNat,
      (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (family g ϕ Y x) +
       sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (family g ϕ Y x)) =
      ϕ x ^ 2 * siteNeighborSinglets l x g := by
  rw [Finset.sum_comm]
  unfold siteNeighborSinglets
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
  congr 1
  · simp_rw [family, sitePairs_smul_real, ← Finset.mul_sum]
    rw [Wall.sum_sitePairs (d := .d3) (stdSign _) g l x (x + (Pi.single a 1 : Sites .d3 L))]
  · simp_rw [family, sitePairs_smul_real, ← Finset.mul_sum]
    rw [Wall.sum_sitePairs (d := .d3) (stdSign _) g l x (x - (Pi.single a 1 : Sites .d3 L))]

private lemma sum_sqn_family {L : ℕ} [NeZero L]
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    ∑ Y : Region .d3 L, ∑ x : Sites .d3 L, sqn (family g ϕ Y x) =
      weightedOccupation ϕ g := by
  rw [Finset.sum_comm]
  unfold weightedOccupation
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [family, sqn_smul_real, ← Finset.mul_sum,
    Wall.sum_sqn_site (d := .d3) (stdSign _) g x]
  rfl

private lemma sum_close_family {L : ℕ} [NeZero L] (l : ℕ)
    (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) (x : Sites .d3 L) :
    ∑ Y : Region .d3 L,
      (if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (family g ϕ Y x) else 0) =
      ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g := by
  have heq : ∀ Y : Region .d3 L,
      (if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (family g ϕ Y x) else 0) =
      ϕ x ^ 2 * (if ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l then
        sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0) := by
    intro Y
    have hiff : (∃ z ∈ Y, Body.Near (4 * l) x z) ↔ (∃ z ∈ Y, torusMaxDist x z ≤ 4 * l) :=
      exists_congr fun z => and_congr_right fun _ =>
        Wall.near_iff_torusMaxDist_le (d := .d3) (4 * l) x z
    by_cases h : ∃ z ∈ Y, torusMaxDist x z ≤ 4 * l
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      exact sqn_smul_real (ϕ x) _
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]
  simp_rw [heq, ← Finset.mul_sum, Wall.sum_close_site (d := .d3) (stdSign _) g (4 * l) x]

/-- **Fixed-shift hole-sector decomposition of `sumM`:**
At every cell shift `v`, `sumM b κ l v (family g ϕ)` is bounded by the `ϕ²`-weighted close-hole
sum plus `O(κ⁻⁴)` global singlet/occupation remainders plus `O(κ⁻² l⁻⁵)` wall-touching
ball-singlet sums. -/
theorem sumM_family_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {L : ℕ} [NeZero L] (b l : ℕ) (κ : ℝ) (v : Sites .d3 L)
        (ϕ : Sites .d3 L → ℝ) (g : TJConf (Sites .d3 L) → ℂ),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 →
        sumM b κ l v (family g ϕ) ≤
          (∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g) +
          (C₀ / κ ^ 4) *
            ((∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 +
             (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 +
             weightedOccupation ϕ g / (l : ℝ) ^ 6) +
          (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
            ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
              wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) := by
  obtain ⟨Cm, hCm, hmark⟩ := marked_site 3 (by norm_num)
  refine ⟨Cm, hCm, ?_⟩
  intro L _ b l κ v ϕ g hl h16 hκ hκ1
  let G := family g ϕ
  have hlL : l ≤ L := by omega
  have hg (Y : Region .d3 L) : IsHoleFamily Y (G Y) := family_valid g ϕ Y
  let e3 : Fin 3 ≃ Fin Dim.d3.toNat := finCongr rfl
  have he3_single (a : Fin 3) :
      (Pi.single (e3 a) 1 : Sites .d3 L) = (Pi.single a 1 : T3 L) := by
    funext j; rfl
  have hpoint (Y : Region .d3 L) (x : Sites .d3 L) :
      (∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (G Y) ω x‖ ^ 2 else 0)
        ∂allMeasure _ _) ≤
      ((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
        (Cm / κ ^ 4) *
          ((∑ a : Fin Dim.d3.toNat,
              (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
               sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
            nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
            sqn (G Y x) / (l : ℝ) ^ 6)) +
      ∑ a : Fin Dim.d3.toNat,
        wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) := by
    let x3 : T3 L := x
    let v3 : T3 L := v
    let Y3 : Finset (T3 L) := Y
    let g3 : T3 L → Cfg (T3 L) → ℂ := G Y
    obtain ⟨hmi, hmb⟩ := hmark L l v3 κ Y3 g3 x3 hl h16 hκ hκ1 (hg Y)
    have hmp := marked_point_le b l κ v3 Y3 g3 x3 hl hlL hκ (hg Y) hmi
    have hsite_sum :
        (∑ a : Fin 3,
          (sitePairs l Y3 x3 (x3 + (Pi.single a 1 : T3 L)) (g3 x3) +
           sitePairs l Y3 x3 (x3 - (Pi.single a 1 : T3 L)) (g3 x3))) =
        ∑ a : Fin Dim.d3.toNat,
          (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
           sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x)) := by
      rw [← e3.sum_comp]
      exact Finset.sum_congr rfl fun a _ => rfl
    have hmb_rhs :
        (if ∃ z ∈ Y3, Body.Near (4 * l) x3 z then sqn (g3 x3) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin 3,
                (sitePairs l Y3 x3 (x3 + (Pi.single a 1 : T3 L)) (g3 x3) +
                 sitePairs l Y3 x3 (x3 - (Pi.single a 1 : T3 L)) (g3 x3))) / (l : ℝ) ^ 3 +
              nearPairs l Y3 x3 (g3 x3) / (l : ℝ) ^ (2 * 3) +
              sqn (g3 x3) / (l : ℝ) ^ (2 * 3)) =
        (if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6) := by
      rw [hsite_sum]
      have hpow : (l : ℝ) ^ (2 * 3) = (l : ℝ) ^ 6 := by norm_num
      rw [hpow]
      rfl
    have hwall_eq :
        (∑ a : Fin 3,
          ((if Body.cellIdx l v3 x3 =
              Body.cellIdx l v3 (x3 + (Pi.single a 1 : T3 L)) then 0 else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y3 x3 (g3 x3)) +
           (if Body.cellIdx l v3 (x3 - (Pi.single a 1 : T3 L)) =
              Body.cellIdx l v3
                (x3 - (Pi.single a 1 : T3 L) + (Pi.single a 1 : T3 L)) then 0 else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y3 x3 (g3 x3)))) =
        ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) := by
      rw [← e3.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hbody :
          ((if Body.cellIdx l v x =
              Body.cellIdx l v (x + (Pi.single (e3 a) 1 : Sites .d3 L)) then (0 : ℝ) else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) +
           (if Body.cellIdx l v (x - (Pi.single (e3 a) 1 : Sites .d3 L)) =
              Body.cellIdx l v
                (x - (Pi.single (e3 a) 1 : Sites .d3 L) + (Pi.single (e3 a) 1 : Sites .d3 L))
            then (0 : ℝ) else
              8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) =
          wallTouchWt l v (e3 a) x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) := by
        unfold wallTouchWt
        split_ifs <;> ring
      exact hbody
    exact hmp.trans (add_le_add (hmb.trans (le_of_eq hmb_rhs)) (le_of_eq hwall_eq))
  have hsumM : sumM b κ l v G ≤
      ∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        (((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6)) +
        ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) :=
    Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => hpoint Y x
  refine hsumM.trans (le_of_eq ?_)
  have h1 : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
      if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) =
      ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_close_family l g ϕ x
  have ha : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
      (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
       sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) =
      ∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_sitePairs_neighbors_family l g ϕ x
  have hb : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, nearPairs l Y x (G Y x)) =
      ∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => sum_nearPairs_family l g ϕ x
  have hc : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, sqn (G Y x)) =
      weightedOccupation ϕ g := sum_sqn_family g ϕ
  have h2 : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
      (Cm / κ ^ 4) *
        ((∑ a : Fin Dim.d3.toNat,
            (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
             sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
          nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
          sqn (G Y x) / (l : ℝ) ^ 6)) =
      (Cm / κ ^ 4) *
        ((∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 +
         (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 +
         weightedOccupation ϕ g / (l : ℝ) ^ 6) := by
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
          ((∑ a : Fin Dim.d3.toNat,
              (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
               sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
            nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
            sqn (G Y x) / (l : ℝ) ^ 6)) =
        (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
            (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
             sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
        (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6 +
        (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, sqn (G Y x)) / (l : ℝ) ^ 6 := by
          have hinner (Y : Region .d3 L) :
              (∑ x : Sites .d3 L,
                ((∑ a : Fin Dim.d3.toNat,
                    (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                     sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
                  nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
                  sqn (G Y x) / (l : ℝ) ^ 6)) =
              (∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
                  (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                   sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              (∑ x : Sites .d3 L, nearPairs l Y x (G Y x)) / (l : ℝ) ^ 6 +
              (∑ x : Sites .d3 L, sqn (G Y x)) / (l : ℝ) ^ 6 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
      _ = _ := by rw [ha, hb, hc]
  have h3 : (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
      wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) =
      (8 / (κ ^ 2 * (l : ℝ) ^ 5)) *
        ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L,
          wallTouchWt l v a x * (ϕ x ^ 2 * nearBallSinglets l x g) := by
    calc
      _ = ∑ x : Sites .d3 L, ∑ Y : Region .d3 L, ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) :=
        Finset.sum_comm
      _ = ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat, ∑ Y : Region .d3 L,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : Fin Dim.d3.toNat, ∑ x : Sites .d3 L, ∑ Y : Region .d3 L,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)) :=
        Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_nearPairs_family l g ϕ x]
        ring
  calc
    (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
        (((if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6)) +
        ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x)))) =
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
          if ∃ z ∈ Y, Body.Near (4 * l) x z then sqn (G Y x) else 0) +
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L,
          (Cm / κ ^ 4) *
            ((∑ a : Fin Dim.d3.toNat,
                (sitePairs l Y x (x + (Pi.single a 1 : Sites .d3 L)) (G Y x) +
                 sitePairs l Y x (x - (Pi.single a 1 : Sites .d3 L)) (G Y x))) / (l : ℝ) ^ 3 +
              nearPairs l Y x (G Y x) / (l : ℝ) ^ 6 +
              sqn (G Y x) / (l : ℝ) ^ 6)) +
      (∑ Y : Region .d3 L, ∑ x : Sites .d3 L, ∑ a : Fin Dim.d3.toNat,
          wallTouchWt l v a x * (8 / (κ ^ 2 * (l : ℝ) ^ 5) * nearPairs l Y x (G Y x))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun Y _ => by rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = _ := by rw [h1, h2, h3]

end HoleSectorSum

end WeakExchange.FixedMarks
