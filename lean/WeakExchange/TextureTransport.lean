-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TextureLoops
import Mathlib

/-! # Straight hops and composite hops for the spatially weighted family -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

section Sums

variable {L : ℕ} [NeZero L]

/-- The energy of the long hops by the vector `v`, for all positions of the holes. -/
def family_hopSum (G : Sections L) (v : T3 L) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, sqn (longHop (G Y) x (x + v))

lemma family_hopSum_nonneg (G : Sections L) (v : T3 L) : 0 ≤ family_hopSum G v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _

lemma family_hopSum_zero (G : Sections L) : family_hopSum G 0 = 0 := by
  refine Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun σ _ => ?_
  have h : swapCfg x x σ = σ := by funext t; simp [swapCfg]
  simp [longHop, h]

/-- Two long hops, one after the other. -/
lemma family_hopSum_add : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (G : Sections L) (v w : Fin 3 → ℤ), 1 ≤ b → C * b ≤ L → (∀ j, |w j| ≤ b) → (∀ j, |(v + w) j| ≤ b) →
    family_hopSum G (tor3 (v + w)) ≤ 3 * family_hopSum G (tor3 v) + 3 * family_hopSum G (tor3 w) + C * (b : ℝ) ^ 2 * kinetic G := by
  obtain ⟨C, hC, H⟩ := exchange_all
  refine ⟨12 * C, by positivity, ?_⟩
  intro L _ b G v w hb hL hw hvw
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hK := kinetic_nonneg G
  have p1 := family_hopSum_nonneg G (tor3 v)
  have p2 := family_hopSum_nonneg G (tor3 w)
  have p3 : 0 ≤ 12 * C * (b : ℝ) ^ 2 * kinetic G := by positivity
  rw [tor3_add]
  by_cases hv0 : (tor3 v : T3 L) = 0
  · rw [hv0, zero_add]; linarith [family_hopSum_nonneg G (0 : T3 L)]
  by_cases hw0 : (tor3 w : T3 L) = 0
  · rw [hw0, add_zero]; linarith [family_hopSum_nonneg G (0 : T3 L)]
  by_cases hs : (tor3 v + tor3 w : T3 L) = 0
  · rw [hs, family_hopSum_zero]; linarith
  have key := H L b G (-(v + w)) (-w) hb (by nlinarith) (fun j => by rw [Pi.neg_apply, abs_neg]; exact hvw j)
    (fun j => by rw [Pi.neg_apply, abs_neg]; exact hw j) (fun h => hs (by rw [← tor3_add,neg_eq_zero.mp h,tor3_zero]))
    (fun h => hw0 (by rw [neg_eq_zero.mp h,tor3_zero]))
    (fun h => hv0 (by rw [(show v = 0 by simpa using neg_injective h),tor3_zero]))
  have each : ∀ (Y : Finset (T3 L)) (x : T3 L), sqn (longHop (G Y) x (x + (tor3 v + tor3 w))) ≤
      3 * sqn (longHop (G Y) x (x + tor3 v)) +
      3 * sqn (longHop (G Y) (x + tor3 v) (x + tor3 v + tor3 w)) +
      12 * HubbardDoping.Spin.pairE x (x + tor3 v) (G Y (x + (tor3 v + tor3 w))) := by
    intro Y x
    have h := longHop_trans (G Y) x (x + tor3 v) (x + (tor3 v + tor3 w)) (fun h => hv0 (by simpa using h))
      (fun h => hw0 (by simpa [add_assoc] using h)) (fun h => hs (by simpa using h))
    rw [add_assoc x]
    linarith
  have s2 : ∀ Y : Finset (T3 L), ∑ x, sqn (longHop (G Y) (x + tor3 v) (x + tor3 v + tor3 w)) =
      ∑ x, sqn (longHop (G Y) x (x + tor3 w)) := fun Y =>
    Equiv.sum_comp (Equiv.addRight (tor3 v : T3 L)) fun x => sqn (longHop (G Y) x (x + tor3 w))
  have s3 : ∀ Y : Finset (T3 L), ∑ x, HubbardDoping.Spin.pairE x (x + tor3 v) (G Y (x + (tor3 v + tor3 w))) =
      ∑ x, HubbardDoping.Spin.pairE (x + tor3 (-(v + w))) (x + tor3 (-w)) (G Y x) := by
    intro Y
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp (Equiv.addRight (tor3 v + tor3 w : T3 L))
      fun x => HubbardDoping.Spin.pairE (x + tor3 (-(v + w))) (x + tor3 (-w)) (G Y x))
    have e1 : x + (tor3 v + tor3 w) + tor3 (-(v + w)) = x := by rw [tor3_neg, tor3_add]; abel
    have e2 : x + (tor3 v + tor3 w) + tor3 (-w) = x + tor3 v := by rw [tor3_neg]; abel
    simp only [Equiv.coe_addRight, e1, e2]
  calc family_hopSum G (tor3 v + tor3 w) ≤ ∑ Y : Finset (T3 L), ∑ x,
        (3 * sqn (longHop (G Y) x (x + tor3 v)) +
          3 * sqn (longHop (G Y) (x + tor3 v) (x + tor3 v + tor3 w)) +
          12 * HubbardDoping.Spin.pairE x (x + tor3 v) (G Y (x + (tor3 v + tor3 w)))) :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => each Y x
    _ = 3 * family_hopSum G (tor3 v) + 3 * family_hopSum G (tor3 w) +
        12 * ∑ Y : Finset (T3 L), ∑ x, HubbardDoping.Spin.pairE (x + tor3 (-(v + w))) (x + tor3 (-w)) (G Y x) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, s2, s3, family_hopSum]
    _ ≤ _ := by linarith

lemma family_hopSum_odd (G : Sections L) (a : Fin 3) (b : ℕ) (k : ℤ) (hk : k % 2 = 1)
    (hkb : |k| ≤ b) (hL : 2 * b + 4 ≤ L) : family_hopSum G (tor3 (Pi.single a k)) ≤ 121 * (b : ℝ) ^ 2 * kinetic G := by
  have hm : k.natAbs ≤ b := by
    have := abs_le.mp hkb
    omega
  have hmR : ((k.natAbs : ℕ) : ℝ) ≤ b := by exact_mod_cast hm
  have hodd : k.natAbs % 2 = 1 := by omega
  rw [kinetic, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  obtain ⟨h1, h2⟩ := straight_hop (G Y) a k.natAbs hodd (by omega)
  have hK : 0 ≤ ∑ a, ∑ x, sqn (hopVec (G Y) a x) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => walk_sqn_nonneg _
  have h3 : 121 * ((k.natAbs : ℕ) : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec (G Y) a x) ≤
      121 * (b : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec (G Y) a x) := by gcongr
  rw [tor3_single]
  rcases Int.natAbs_eq k with h | h
  · refine le_trans (le_of_eq ?_) (h1.trans h3)
    nth_rewrite 1 [h]
    simp
  · refine le_trans (le_of_eq ?_) (h2.trans h3)
    nth_rewrite 1 [h]
    simp [sub_eq_add_neg, Pi.single_neg]

end Sums

/-- Long hops along a coordinate direction. -/
lemma family_hopSum_axis : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (G : Sections L) (a : Fin 3) (k : ℤ), 1 ≤ b → C * b ≤ L → |k| ≤ b → family_hopSum G (tor3 (Pi.single a k)) ≤ C * (b : ℝ) ^ 2 * kinetic G := by
  obtain ⟨C, hC, H⟩ := family_hopSum_add
  refine ⟨C + 726, by positivity, ?_⟩
  intro L _ b G a k hb hL hk
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK := kinetic_nonneg G
  have hbK : 0 ≤ (b : ℝ) ^ 2 * kinetic G := by positivity
  have hL' : 2 * b + 4 ≤ L := by
    have : (2 * b + 4 : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  rcases Int.emod_two_eq_zero_or_one k with h0 | h0
  · by_cases hk0 : k = 0
    · subst hk0
      rw [Pi.single_zero, tor3_zero, family_hopSum_zero]
      positivity
    obtain ⟨e, he, he'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ |k - e| ≤ b := by
      rcases lt_or_gt_of_ne hk0 with h | h
      · exact ⟨-1, Or.inr rfl, by rw [abs_le] at hk ⊢; omega⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_le] at hk ⊢; omega⟩
    have heb : |e| ≤ b := by rcases he with rfl | rfl <;> simp <;> omega
    have hsum : (Pi.single a (k - e) + Pi.single a e : Fin 3 → ℤ) = Pi.single a k := by
      rw [← Pi.single_add, sub_add_cancel]
    have hs : ∀ (t : ℤ), |t| ≤ b → ∀ j, |(Pi.single a t : Fin 3 → ℤ) j| ≤ b := by
      intro t ht j
      by_cases h : j = a
      · subst h; simpa using ht
      · simp [h]
    have h1 := H L b G (Pi.single a (k - e)) (Pi.single a e) hb (by nlinarith) (hs e heb)
      (by rw [hsum]; exact hs k hk)
    rw [hsum] at h1
    have h2 := family_hopSum_odd G a b (k - e) (by omega) he' hL'
    have h3 := family_hopSum_odd G a b e (by omega) heb hL'
    linarith
  · have h1 := family_hopSum_odd G a b k h0 hk hL'
    nlinarith

/-- **Lemma D.1 (a)**, summed over all positions of the holes. -/
theorem family_long_hop : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (G : Sections L) (u : Fin 3 → ℤ), 1 ≤ b → C * b ≤ L → (∀ j, |u j| ≤ b) →
    ∑ Y : Finset (T3 L), ∑ x, sqn (longHop (G Y) x (x + fun j => (u j : ZMod L))) ≤ C * (b : ℝ) ^ 2 * kinetic G := by
  obtain ⟨C₁, h1, H1⟩ := family_hopSum_add
  obtain ⟨C₂, h2, H2⟩ := family_hopSum_axis
  refine ⟨4 * C₁ + 21 * C₂, by positivity, ?_⟩
  intro L _ b G u hb hL hu
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL1 : C₁ * b ≤ L := by nlinarith [mul_nonneg h1.le hb0, mul_nonneg h2.le hb0]
  have hL2 : C₂ * b ≤ L := by nlinarith [mul_nonneg h1.le hb0, mul_nonneg h2.le hb0]
  have axis := fun a => H2 L b G a (u a) hb hL2 (hu a)
  have hu012 : u = Pi.single 0 (u 0) + Pi.single 1 (u 1) + Pi.single 2 (u 2) := by
    funext j; fin_cases j <;> simp
  have s1 := H1 L b G (Pi.single 0 (u 0)) (Pi.single 1 (u 1)) hb hL1
    (fun j => by fin_cases j <;> simp [hu]) (fun j => by fin_cases j <;> simp [hu])
  have s2 := H1 L b G (Pi.single 0 (u 0) + Pi.single 1 (u 1)) (Pi.single 2 (u 2)) hb hL1
    (fun j => by fin_cases j <;> simp [hu]) (fun j => by rw [← hu012]; exact hu j)
  rw [← hu012] at s2
  change family_hopSum G (tor3 u) ≤ _
  linarith [axis 0, axis 1, axis 2]

end WeakExchange.Texture
