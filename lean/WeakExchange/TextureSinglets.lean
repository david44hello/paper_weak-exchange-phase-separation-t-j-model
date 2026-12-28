-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TextureLoops
import all HubbardTexture.Angle.SingletSum
import all HubbardDoping.Body.Reduce
import all HubbardDoping.Body.Bonds
import Mathlib

/-! # Singlets across the wall for the weighted family -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

private lemma family_singletSum_offsets :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (G : Sections L) (u u' : Fin 3 → ℤ), 5 ≤ l → 4 * A * l ≤ L → 1 ≤ M → M ≤ l →
      (∀ j, |u j| ≤ ((M + 1 : ℕ) : ℤ)) → (∀ j, |u' j| ≤ ((M + 1 : ℕ) : ℤ)) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      (∑ Y : Finset (T3 L), ∑ x : T3 L, reduction_loopTerm Y x u u' (G Y x)) ≤
        4 * A * ((M : ℝ) ^ 2 * kinetic G) ∧
      (∑ Y : Finset (T3 L), ∑ x : T3 L, sitePairs l Y x (x + fun j => (u j : ZMod L)) (G Y x)) ≤
        11664 * A * (l : ℝ) ^ 3 * ((l : ℝ) ^ 2 * kinetic G) := by
  obtain ⟨A, hA, hbound⟩ := exchange_restricted
  refine ⟨A, hA, ?_⟩
  intro L _ l M G u u' hl hL hM hMl hu hu' hu0 hu0' hne
  have hk := kinetic_nonneg G
  have hAL : A * ((4 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    push_cast
    linarith
  have hM1 : ((M + 1 : ℕ) : ℝ) ≤ ((4 * l : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 4 * l)
  constructor
  · have h := hbound L (M + 1) G u u' (by omega) ((mul_le_mul_of_nonneg_left hM1 hA.le).trans hAL) hu hu'
      hu0 hu0' hne
    refine h.trans ?_
    have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc
      A * ((M + 1 : ℕ) : ℝ) ^ 2 * kinetic G ≤ A * (4 * (M : ℝ) ^ 2) * kinetic G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA.le) hk
      _ = _ := by ring
  · have hbase : 0 ≤ 16 * A * ((l : ℝ) ^ 2 * kinetic G) := by positivity
    have hterm (w : Fin 3 → ℤ) (hw : ∀ j, |w j| ≤ ((4 * l : ℕ) : ℤ)) :
        (∑ Y : Finset (T3 L), ∑ x : T3 L, reduction_loopTerm Y x u w (G Y x)) ≤
          16 * A * ((l : ℝ) ^ 2 * kinetic G) := by
      by_cases hzero : u = 0 ∨ w = 0 ∨ u = w
      · have hz (Y : Finset (T3 L)) (x : T3 L) : reduction_loopTerm Y x u w (G Y x) = 0 :=
          reduction_loop_degenerate Y x u w (G Y x) hzero
        simp only [hz, Finset.sum_const_zero]
        exact hbase
      · have hw0 : w ≠ 0 := fun h => hzero (Or.inr (Or.inl h))
        have hw1 : u ≠ w := fun h => hzero (Or.inr (Or.inr h))
        refine (hbound L (4 * l) G u w (by omega) hAL (fun j => (hu j).trans (by omega)) hw hu0 hw0
          hw1).trans (le_of_eq ?_)
        push_cast
        ring
    calc
      _ ≤ ∑ Y : Finset (T3 L), ∑ x : T3 L, ∑ i : reduction_offsets 3 l,
          reduction_loopTerm Y x u (reduction_offset l i) (G Y x) :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => reduction_site_offset_sum l Y x u (G Y x)
      _ = ∑ i : reduction_offsets 3 l, ∑ Y : Finset (T3 L), ∑ x : T3 L,
          reduction_loopTerm Y x u (reduction_offset l i) (G Y x) := reduction_sum_rotate _
      _ ≤ ∑ _i : reduction_offsets 3 l, 16 * A * ((l : ℝ) ^ 2 * kinetic G) :=
        Finset.sum_le_sum fun i _ => hterm (reduction_offset l i) (reduction_offset_bound l i)
      _ = (Fintype.card (reduction_offsets 3 l) : ℝ) * (16 * A * ((l : ℝ) ^ 2 * kinetic G)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((9 : ℝ) ^ 3 * (l : ℝ) ^ 3) * (16 * A * ((l : ℝ) ^ 2 * kinetic G)) :=
        mul_le_mul_of_nonneg_right (reduction_offsets_card l (by omega)) hbase
      _ = _ := by ring

/-- The sum of the energies for two fixed offsets from the hole. -/
private lemma family_singletSum_energy_sum :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (κ : ℝ) (G : Sections L) (u u' : Fin 3 → ℤ), 5 ≤ l → 4 * A * l ≤ L → 1 ≤ M → M ≤ l →
      (∀ j, |u j| ≤ ((M + 1 : ℕ) : ℤ)) → (∀ j, |u' j| ≤ ((M + 1 : ℕ) : ℤ)) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      ∑ Y : Finset (T3 L), ∑ z : T3 L, singletSum_energy κ l Y (G Y) (z + fun j => (u j : ZMod L))
        (z + fun j => (u' j : ZMod L)) z ≤
      4 * A * ((M : ℝ) ^ 2 * kinetic G) + 23328 * A * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G) +
        mass G / (l : ℝ) ^ 3 := by
  obtain ⟨A, hA, h⟩ := family_singletSum_offsets
  refine ⟨A, hA, ?_⟩
  intro L _ l M κ G u u' hl hL hM hMl hu hu' hu0 hu0' hne
  obtain ⟨h1, h2⟩ := h L l M G u u' hl hL hM hMl hu hu' hu0 hu0' hne
  obtain ⟨-, h3⟩ := h L l M G u' u hl hL hM hMl hu' hu hu0' hu0 hne.symm
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 3 := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hsum : ∑ Y : Finset (T3 L), ∑ z : T3 L, singletSum_energy κ l Y (G Y) (z + fun j => (u j : ZMod L))
        (z + fun j => (u' j : ZMod L)) z =
      (∑ Y : Finset (T3 L), ∑ x : T3 L, reduction_loopTerm Y x u u' (G Y x)) +
      (κ ^ 2 + 1 / (l : ℝ) ^ 3) *
        (((∑ Y : Finset (T3 L), ∑ x : T3 L, sitePairs l Y x (x + fun j => (u j : ZMod L)) (G Y x)) +
          (∑ Y : Finset (T3 L), ∑ x : T3 L, sitePairs l Y x (x + fun j => (u' j : ZMod L)) (G Y x))) /
            (l : ℝ) ^ 3) +
      mass G / (l : ℝ) ^ 3 := by
    unfold mass
    simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun z _ => ?_
    unfold singletSum_energy reduction_loopTerm
    congr!
  rw [hsum]
  refine add_le_add (add_le_add h1 ?_) le_rfl
  have h4 := add_le_add h2 h3
  have h5 : 0 ≤ κ ^ 2 + 1 / (l : ℝ) ^ 3 := by positivity
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hl0.le) h5).trans (le_of_eq ?_)
  field_simp
  ring

private lemma family_singletSum_loop_estimate (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ 16 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T3 L) (κ : ℝ)
        (G : Sections L) (a : Fin 3),
        5 ≤ l → C * l ≤ L → 1 ≤ M → M ≤ l →
        D * (∑ Y : Finset (T3 L), ∑ s,
          singletSum_majorant κ l M v Y (G Y) a s) ≤
          C * ((M : ℝ) ^ 2 * kinetic G +
            (κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G +
            mass G / (l : ℝ) ^ 3) := by
  obtain ⟨A, hA, h⟩ := family_singletSum_energy_sum
  refine ⟨16 + 4 * A + D * (46656 * A + 8 * A + 2), by positivity, ?_, ?_⟩
  · have h1 : 0 ≤ 4 * A + D * (46656 * A + 8 * A + 2) := by positivity
    linarith
  intro L _ l M v κ G a hl hL hM hMl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hAL : 4 * A * l ≤ L := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl0) hL
    have h1 : 0 ≤ D * (46656 * A + 8 * A + 2) := by positivity
    linarith
  have hb (c : ℤ) (hc : |c| ≤ ((M + 1 : ℕ) : ℤ)) : ∀ j, |(Pi.single a c : Fin 3 → ℤ) j| ≤ ((M + 1 : ℕ) : ℤ) := by
    intro j
    by_cases hj : j = a
    · subst hj
      simpa using hc
    · rw [Pi.single_eq_of_ne hj, abs_zero]
      positivity
  have hn (c c' : ℤ) (hc : c ≠ c') : (Pi.single a c : Fin 3 → ℤ) ≠ Pi.single a c' :=
    fun e => hc (Pi.single_injective a e)
  have hn0 (c : ℤ) (hc : c ≠ 0) : (Pi.single a c : Fin 3 → ℤ) ≠ 0 := fun e => hc (by simpa using congrFun e a)
  have c1 : |(1 : ℤ)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_one]
    omega
  have c2 : |((M : ℤ) + 1)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  have c3 : |(-1 : ℤ)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_neg]
    exact c1
  have c4 : |(-((M : ℤ) + 1))| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_neg]
    exact c2
  have r1 := h L l M κ G (Pi.single a 1) (Pi.single a ((M : ℤ) + 1)) hl hAL hM hMl (hb _ c1) (hb _ c2)
    (hn0 _ (by omega)) (hn0 _ (by omega)) (hn _ _ (by omega))
  have r2 := h L l M κ G (Pi.single a (-((M : ℤ) + 1))) (Pi.single a (-1)) hl hAL hM hMl (hb _ c4)
    (hb _ c3) (hn0 _ (by omega)) (hn0 _ (by omega)) (hn _ _ (by omega))
  simp only [singletSum_cast] at r1 r2
  have e1 (Y : Finset (T3 L)) :
      ∑ s : T3 L, singletSum_energy κ l Y (G Y) s (sh a M s) (s - ee a) =
        ∑ z : T3 L, singletSum_energy κ l Y (G Y) (z + Pi.single a ((1 : ℤ) : ZMod L))
          (z + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L)) z := by
    refine Fintype.sum_equiv (Equiv.subRight (ee a)) _ _ fun s => ?_
    have k1 : (s - ee a) + Pi.single a ((1 : ℤ) : ZMod L) = s := by
      rw [Int.cast_one, sub_add_cancel]
    have k2 : (s - ee a) + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L) = sh a M s := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [sh, ee]
      · simp [sh, ee, hj]
    rw [Equiv.subRight_apply, k1, k2]
  have e2 (Y : Finset (T3 L)) :
      ∑ s : T3 L, singletSum_energy κ l Y (G Y) s (sh a M s) (sh a M s + ee a) =
        ∑ z : T3 L, singletSum_energy κ l Y (G Y) (z + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L))
          (z + Pi.single a ((-1 : ℤ) : ZMod L)) z := by
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single a (M : ZMod L) + ee a)) _ _ fun s => ?_
    have k0 : s + (Pi.single a (M : ZMod L) + ee a) = sh a M s + ee a := by
      unfold sh
      rw [add_assoc]
    have k1 : (sh a M s + ee a) + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L) = s := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [sh, ee]
      · simp [sh, ee, hj]
    have k2 : (sh a M s + ee a) + Pi.single a ((-1 : ℤ) : ZMod L) = sh a M s := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [sh, ee]
      · simp [sh, ee, hj]
    rw [Equiv.coe_addRight]
    beta_reduce
    rw [k0, k1, k2]
  have hmaj : ∑ Y : Finset (T3 L), ∑ s, singletSum_majorant κ l M v Y (G Y) a s ≤
      2 * (4 * A * ((M : ℝ) ^ 2 * kinetic G) +
        23328 * A * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G) + mass G / (l : ℝ) ^ 3) := by
    calc
      _ ≤ ∑ Y : Finset (T3 L), ∑ s, (singletSum_energy κ l Y (G Y) s (sh a M s) (s - ee a) +
          singletSum_energy κ l Y (G Y) s (sh a M s) (sh a M s + ee a)) := by
        refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun s _ => ?_
        unfold singletSum_majorant
        split_ifs
        · exact le_rfl
        · exact add_nonneg (singletSum_energy_nonneg _ _ _ _ _ _ _) (singletSum_energy_nonneg _ _ _ _ _ _ _)
      _ = (∑ Y : Finset (T3 L), ∑ z : T3 L, singletSum_energy κ l Y (G Y) (z + Pi.single a ((1 : ℤ) : ZMod L))
            (z + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L)) z) +
          ∑ Y : Finset (T3 L), ∑ z : T3 L, singletSum_energy κ l Y (G Y)
            (z + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L)) (z + Pi.single a ((-1 : ℤ) : ZMod L)) z := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_add_distrib, e1, e2]
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add r1 r2
  have hk := kinetic_nonneg G
  have hh := mass_nonneg G
  have n1 : 0 ≤ (M : ℝ) ^ 2 * kinetic G := by positivity
  have n2 : 0 ≤ (κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G := by positivity
  have n3 : 0 ≤ mass G / (l : ℝ) ^ 3 := by positivity
  refine (mul_le_mul_of_nonneg_left hmaj hD.le).trans ?_
  generalize (M : ℝ) ^ 2 * kinetic G = x1 at *
  generalize (κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G = x2 at *
  generalize mass G / (l : ℝ) ^ 3 = x3 at *
  have m1 := mul_nonneg hA.le n1
  have m2 := mul_nonneg hA.le n2
  have m3 := mul_nonneg hA.le n3
  have w1 := mul_nonneg hD.le m1
  have w2 := mul_nonneg hD.le m2
  have w3 := mul_nonneg hD.le m3
  have q1 := mul_nonneg hD.le n1
  have q2 := mul_nonneg hD.le n2
  nlinarith

/-- Lemma 6.1, summed over all pairs `s`, `s + M e_a` and all positions of the holes. -/
theorem family_singlet_sum : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T3 L) (κ : ℝ)
    (G : Sections L) (a : Fin 3), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    1 ≤ M → M ≤ l → (∀ Y, IsHoleFamily Y (G Y)) →
    (∀ Y, Integrable (fun ω => errSing κ l v Y (G Y) a M ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errSing κ l v Y (G Y) a M ω ∂allMeasure _ _ ≤
      C * ((M : ℝ) ^ 2 * kinetic G + (κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G +
        mass G / (l : ℝ) ^ 3) := by
  classical
  rcases singletSum_label_estimate with ⟨D, hD, hlabel⟩
  rcases family_singletSum_loop_estimate D hD with ⟨C, hC, hC16, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro L inst l M v κ G a hl hL hκ hκ1 hM hMl hG
  have h16 : 16 * l ≤ L := by
    have hreal : (16 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right hC16 (Nat.cast_nonneg l)).trans hL
    exact_mod_cast hreal
  have hY : ∀ Y : Finset (T3 L),
      Integrable (fun ω => errSing κ l v Y (G Y) a M ω)
          (allMeasure _ _) ∧
        (∫ ω, errSing κ l v Y (G Y) a M ω ∂allMeasure _ _) ≤
          D * ∑ s, singletSum_majorant κ l M v Y (G Y) a s := by
    intro Y
    exact hlabel L l M v κ Y (G Y) a hl h16 hκ hκ1 hM hMl
      (hG Y)
  refine ⟨fun Y => (hY Y).1, ?_⟩
  calc
    (∑ Y : Finset (T3 L),
        ∫ ω, errSing κ l v Y (G Y) a M ω ∂allMeasure _ _) ≤
        ∑ Y : Finset (T3 L),
          D * ∑ s, singletSum_majorant κ l M v Y (G Y) a s :=
      Finset.sum_le_sum (fun Y _ => (hY Y).2)
    _ = D * (∑ Y : Finset (T3 L), ∑ s,
        singletSum_majorant κ l M v Y (G Y) a s) := by
      rw [Finset.mul_sum]
    _ ≤ C * ((M : ℝ) ^ 2 * kinetic G +
        (κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinetic G +
        mass G / (l : ℝ) ^ 3) :=
      hbound L l M v κ G a hl hL hM hMl

end WeakExchange.Texture
