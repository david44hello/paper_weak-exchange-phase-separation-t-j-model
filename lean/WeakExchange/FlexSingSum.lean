-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexSing
public import HubbardTexture.Angle.SingletSum
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import all HubbardTexture.Angle.SingletSum
import all WeakExchange.FlexBonds
import Mathlib

/-! # Label sums through two rectangular cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture MeasureTheory Classical

variable [Mesh]

section Auxiliary

variable {L : ℕ} [NeZero L]

private def singletSum_cells (l M : ℕ) (v : T3 L) (a : Fin 3) (s : T3 L) : Prop :=
  cellIdx l v s ≠ cellIdx l v (sh a M s) ∧
    ∃ k, 2 ≤ k ∧ k < M ∧
      (∀ i ≤ k, cellIdx l v (sh a i (s - ee a)) = cellIdx l v s) ∧
      ∀ i, k < i → i ≤ M + 2 →
        cellIdx l v (sh a i (s - ee a)) = cellIdx l v (sh a M s)

private def singletSum_majorant (κ : ℝ) (l M : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (a : Fin 3) (s : T3 L) : ℝ :=
  if singletSum_cells l M v a s then
    singletSum_energy κ l Y g s (sh a M s) (s - ee a) +
      singletSum_energy κ l Y g s (sh a M s) (sh a M s + ee a)
  else 0

private lemma singletSum_cells_of_line
    (κ : ℝ) (l M : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (a : Fin 3) (s : T3 L)
    (h : LineOK κ l v Y ω a M s) :
    singletSum_cells l M v a s :=
  ⟨h.2.1, h.2.2.2⟩

private lemma singletSum_endpoint_cells
    (l M : ℕ) (v : T3 L) (a : Fin 3) (s : T3 L)
    (h : singletSum_cells l M v a s) :
    cellIdx l v (s - ee a) = cellIdx l v s ∧
      cellIdx l v (sh a M s + ee a) = cellIdx l v (sh a M s) := by
  rcases h.2 with ⟨k, hk, hkM, hfirst, hlast⟩
  constructor
  · have hz := hfirst 0 (by omega)
    simpa only [singletSum_sh_zero] using hz
  · have hz := hlast (M + 2) (by omega) (le_refl _)
    simpa only [singletSum_sh_right] using hz

private lemma singletSum_endpoint_ne
    (l M : ℕ) (v : T3 L) (a : Fin 3) (s : T3 L)
    (h : singletSum_cells l M v a s) :
    s ≠ s - ee a ∧ sh a M s ≠ sh a M s + ee a := by
  have he : ee a ≠ (0 : T3 L) := by
    intro he
    have hone : (1 : ZMod L) = 0 := by
      have ha := congrFun he a
      simpa [ee, Pi.single_apply] using ha
    have hM : (M : ZMod L) = 0 := by
      calc
        (M : ZMod L) = (M : ZMod L) * 1 := (mul_one _).symm
        _ = 0 := by rw [hone, mul_zero]
    have hs : sh a M s = s := by
      simp [sh, hM]
    exact h.1 (congrArg (cellIdx l v) hs.symm)
  constructor
  · intro hs
    apply he
    have hs' : s = s + ee a := sub_eq_iff_eq_add.mp hs.symm
    have heq : s + ee a = s + 0 := by
      simpa only [add_zero] using hs'.symm
    exact add_left_cancel heq
  · intro hs
    apply he
    have heq : sh a M s + ee a = sh a M s + 0 := by
      simpa only [add_zero] using hs.symm
    exact add_left_cancel heq

private lemma singletSum_cross_endpoint_ne
    (l M : ℕ) (v : T3 L) (a : Fin 3) (s : T3 L)
    (h : singletSum_cells l M v a s) :
    sh a M s ≠ s - ee a ∧ s ≠ sh a M s + ee a := by
  have hc := singletSum_endpoint_cells l M v a s h
  constructor
  · intro hs
    exact h.1 (hc.1.symm.trans (congrArg (cellIdx l v) hs.symm))
  · intro hs
    exact h.1 ((congrArg (cellIdx l v) hs).trans hc.2)

private lemma singletSum_unflipped_endpoints
    (l M : ℕ) (v : T3 L) (a : Fin 3) (s : T3 L)
    (ω : T3 L → Label (T3 L))
    (h : ∀ i ≤ M + 2, ¬Flipped l v ω (sh a i (s - ee a))) :
    ¬Flipped l v ω s ∧ ¬Flipped l v ω (sh a M s) := by
  constructor
  · have hs := h 1 (by omega)
    simpa only [singletSum_sh_one] using hs
  · have hs := h (M + 1) (by omega)
    simpa only [singletSum_sh_next] using hs

private lemma singletSum_near
    (l M : ℕ) (v : T3 L) (a : Fin 3) (s : T3 L)
    (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hM : 1 ≤ M) (hMl : M ≤ l)
    (h : singletSum_cells l M v a s) :
    (∀ r, cellIdx l v r = cellIdx l v s ∨
        cellIdx l v r = cellIdx l v (sh a M s) →
      Near (4 * l) (s - ee a) r) ∧
    (∀ r, cellIdx l v r = cellIdx l v s ∨
        cellIdx l v r = cellIdx l v (sh a M s) →
      Near (4 * l) (sh a M s + ee a) r) := by
  have hc := singletSum_endpoint_cells l M v a s h
  have hM' : |((M : ℤ) + 1)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  have hM'' : |(-((M : ℤ) + 1))| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_neg]
    exact hM'
  have e1 : (s - ee a) + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L) = sh a M s := by
    ext j
    by_cases hj : j = a
    · subst hj
      simp [sh, ee] <;> ring
    · simp [sh, ee, hj]
  have e2 : (sh a M s + ee a) + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L) = s := by
    ext j
    by_cases hj : j = a
    · subst hj
      simp [sh, ee] <;> ring
    · simp [sh, ee, hj]
  constructor
  · rintro r (hr | hr)
    · exact near_own_cell l hl hL v _ r (hr.trans hc.1.symm)
    · have h1 := near_of_same_cell l (by omega) (by omega) v (sh a M s) r hr.symm
      rw [← e1] at h1
      exact near_mono (by omega) (singletSum_shift a _ hM' h1)
  · rintro r (hr | hr)
    · have h1 := near_of_same_cell l (by omega) (by omega) v s r hr.symm
      have h2 : Near (2 * l) ((sh a M s + ee a) + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L)) r := by
        rw [e2]
        exact h1
      exact near_mono (by omega) (singletSum_shift a _ hM'' h2)
    · exact near_own_cell l hl hL v _ r (hr.trans hc.2.symm)

end Auxiliary

omit [Mesh] in
private lemma singletSum_label_estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l M : ℕ) (v : T3 L) (κ : ℝ)
        (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
        1 ≤ M → M ≤ l → IsHoleFamily Y g →
        Integrable (fun ω => errSing κ l v Y g a M ω) (allMeasure _ _) ∧
        (∫ ω, errSing κ l v Y g a M ω ∂allMeasure _ _) ≤
          C * ∑ s, singletSum_majorant κ l M v Y g a s := by
  classical
  rcases singlet_identity with ⟨C, hC, hid⟩
  refine ⟨C, hC, ?_⟩
  intro _ L inst l M v κ Y g a hl hL hκ hκ1 hM hMl hg
  let H : T3 L → (T3 L → Label (T3 L)) → ℝ := fun s ω =>
    if LineOK κ l v Y ω a M s then
      ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 +
        ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2
    else 0
  have hterm : ∀ s,
      Integrable (H s) (allMeasure _ _) ∧
        (∫ ω, H s ω ∂allMeasure _ _) ≤
          C * singletSum_majorant κ l M v Y g a s := by
    intro s
    by_cases hstatic : singletSum_cells l M v a s
    · have hcells := singletSum_endpoint_cells l M v a s hstatic
      have hne := singletSum_endpoint_ne l M v a s hstatic
      have hcross := singletSum_cross_endpoint_ne l M v a s hstatic
      have hnear := singletSum_near l M v a s hl hL hM hMl hstatic
      have hleft :=
        hid L l v κ Y g s (sh a M s) (s - ee a)
          hl hL hκ hκ1 hg hne.1 hcross.1 hstatic.1
          (Or.inl hcells.1) hnear.1
      have hright :=
        hid L l v κ Y g s (sh a M s) (sh a M s + ee a)
          hl hL hκ hκ1 hg hcross.2 hne.2 hstatic.1
          (Or.inr hcells.2) hnear.2
      let W : (T3 L → Label (T3 L)) → Prop := fun ω =>
        WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a M s)) ∧
          ¬Flipped l v ω s ∧ ¬Flipped l v ω (sh a M s)
      let f₁ : (T3 L → Label (T3 L)) → ℝ := fun ω =>
        if W ω then ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 else 0
      let f₂ : (T3 L → Label (T3 L)) → ℝ := fun ω =>
        if W ω then
          ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2
        else 0
      have hi₁ : Integrable f₁ (allMeasure _ _) := hleft.1
      have hi₂ : Integrable f₂ (allMeasure _ _) := hright.1
      have hb₁ : (∫ ω, f₁ ω ∂allMeasure _ _) ≤
          C * singletSum_energy κ l Y g s (sh a M s) (s - ee a) :=
        hleft.2
      have hb₂ : (∫ ω, f₂ ω ∂allMeasure _ _) ≤
          C * singletSum_energy κ l Y g s (sh a M s) (sh a M s + ee a) :=
        hright.2
      let F : (T3 L → Label (T3 L)) → ℝ := fun ω => f₁ ω + f₂ ω
      let B : Set (T3 L → Label (T3 L)) :=
        {ω | ∀ i ≤ M + 2, ¬Flipped l v ω (sh a i (s - ee a))}
      have hB : MeasurableSet B := by
        simpa only [B, Flipped] using
          (measurable_flips (L := L)
            (fun flips => ∀ i ≤ M + 2,
              sh a i (s - ee a) ∉
                flips (cellIdx l v (sh a i (s - ee a)))))
      have hFi : Integrable F (allMeasure _ _) := hi₁.add hi₂
      have hF0 : ∀ ω, 0 ≤ F ω := by
        intro ω
        dsimp [F, f₁, f₂]
        split_ifs <;> positivity
      have hH : H s = B.indicator F := by
        funext ω
        by_cases hb : ω ∈ B
        · have hn := singletSum_unflipped_endpoints l M v a s ω hb
          by_cases hw :
              WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a M s))
          · have hline : LineOK κ l v Y ω a M s :=
              ⟨hw, hstatic.1, hb, hstatic.2⟩
            have hW : W ω := ⟨hw, hn.1, hn.2⟩
            simp only [H, ite_eq_left hline, Set.indicator_of_mem hb,
              F, f₁, f₂, ite_eq_left hW]
          · have hline : ¬LineOK κ l v Y ω a M s := fun h => hw h.1
            have hW : ¬W ω := fun h => hw h.1
            simp only [H, ite_eq_right hline, Set.indicator_of_mem hb,
              F, f₁, f₂, ite_eq_right hW, add_zero]
        · have hline : ¬LineOK κ l v Y ω a M s :=
            fun h => hb h.2.2.1
          simp only [H, ite_eq_right hline, Set.indicator_of_notMem hb]
      have hHi : Integrable (H s) (allMeasure _ _) := by
        rw [hH]
        exact hFi.indicator hB
      have hmono :
          (∫ ω, H s ω ∂allMeasure _ _) ≤
            ∫ ω, F ω ∂allMeasure _ _ := by
        apply integral_mono hHi hFi
        intro ω
        rw [hH]
        by_cases hb : ω ∈ B
        · simp only [Set.indicator_of_mem hb, le_refl]
        · simpa only [Set.indicator_of_notMem hb] using hF0 ω
      refine ⟨hHi, ?_⟩
      calc
        (∫ ω, H s ω ∂allMeasure _ _) ≤
            ∫ ω, F ω ∂allMeasure _ _ := hmono
        _ = (∫ ω, f₁ ω ∂allMeasure _ _) +
            (∫ ω, f₂ ω ∂allMeasure _ _) := integral_add hi₁ hi₂
        _ ≤ C * singletSum_energy κ l Y g s (sh a M s) (s - ee a) +
            C * singletSum_energy κ l Y g s (sh a M s)
              (sh a M s + ee a) := add_le_add hb₁ hb₂
        _ = C * singletSum_majorant κ l M v Y g a s := by
          simp only [singletSum_majorant, ite_eq_left hstatic, mul_add]
    · have hbad : ∀ ω, ¬LineOK κ l v Y ω a M s := by
        intro ω h
        exact hstatic (singletSum_cells_of_line κ l M v Y ω a s h)
      have hzero : H s = fun _ => 0 := by
        funext ω
        simp only [H, ite_eq_right (hbad ω)]
      constructor <;> simp [hzero, singletSum_majorant, hstatic]
  constructor
  · change Integrable (fun ω => ∑ s, H s ω) (allMeasure _ _)
    exact integrable_finsetSum _ (fun s _ => (hterm s).1)
  · change (∫ ω, (∑ s, H s ω) ∂allMeasure _ _) ≤ _
    rw [integral_finsetSum _ (fun s _ => (hterm s).1)]
    calc
      (∑ s, ∫ ω, H s ω ∂allMeasure _ _) ≤
          ∑ s, C * singletSum_majorant κ l M v Y g a s :=
        Finset.sum_le_sum (fun s _ => (hterm s).2)
      _ = C * ∑ s, singletSum_majorant κ l M v Y g a s := by
        rw [Finset.mul_sum]

end WeakExchange.Flex
