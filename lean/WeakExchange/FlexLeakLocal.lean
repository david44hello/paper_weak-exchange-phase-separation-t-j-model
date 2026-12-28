-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the OutsideCells local plaquette estimate to smooth exchange on arbitrary cells.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexSinglet
public import WeakExchange.OutsideCells
public import WeakExchange.SpinWallsBase
public import WeakExchange.CrudeSigma
import Mathlib

/-! # Leakage outside the low windows of a smooth exchange reading -/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open scoped Classical

variable {d : Dim} {L l : ℕ} [NeZero L] {τ : ℝ} {P : Finset (Region d L)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A classification may exclude entire cells where the input has no holes. -/
def KeepsLow (f : TJConf (Sites d L) → H)
    (Ω : ReadOutcome d L τ P → Region d L) : Prop :=
  ∀ s x, Exclusion.siteWt f x ≠ 0 → x ∈ lowExchangeRegion P s → x ∈ Ω s

/-- The local plaquette sum runs over ordered nearest-neighbor pairs only. -/
def nearSinglets (b : ℕ) (x : Sites d L) (f : TJConf (Sites d L) → H) : ℝ :=
  ∑ u : Sites d L, ∑ v : Sites d L,
    if (torusGraph d.toNat L).Adj u v ∧ Near b x u ∧ Near b x v then
      singletIn u v (fun η => η x = none) f else 0

omit [InnerProductSpace ℝ H] in
lemma nearSinglets_nonneg (b : ℕ) (x : Sites d L) (f : TJConf (Sites d L) → H) :
    0 ≤ nearSinglets b x f := by
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split
  · exact Finset.sum_nonneg fun η _ => by split <;> positivity
  · exact le_rfl

lemma singlets_vacancyWave_le_near (D : Region d L) (x : Sites d L)
    (hd : ∀ y ∈ D, torusMaxDist x y ≤ 2*l) (f : TJConf (Sites d L) → H) :
    singlets d D (vacancyWave x f) ≤ nearSinglets (2*l) x f / 2 := by
  have hn (y) (hy : y ∈ D) : Near (2*l) x y := by
    obtain ⟨u,hu,he⟩ := (Wall.near_iff_torusMaxDist_le _ x y).mpr (hd y hy)
    exact ⟨u,hu,he⟩
  let g := fun u v : Sites d L =>
    if (torusGraph d.toNat L).Adj u v ∧ Near (2*l) x u ∧ Near (2*l) x v then
      singletIn u v (fun η => η x = none) f else 0
  have hg (u v) : 0 ≤ g u v := by
    unfold g
    split
    · exact Finset.sum_nonneg fun η _ => by split <;> positivity
    · exact le_rfl
  rw [singlets_vacancyWave, bonds, Finset.sum_filter, Finset.sum_product]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ u ∈ D, ∑ v ∈ D, g u v := by
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        simp only [g, hn u hu, hn v hv, and_true]
    _ ≤ ∑ u, ∑ v, g u v := by
        refine (Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) (fun v _ _ => hg u v)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
          (fun u _ _ => Finset.sum_nonneg fun v _ => hg u v)
    _ = _ := rfl

lemma siteWt_readWave_of_zero (hτ : 0 < τ)
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (s : ReadOutcome d L τ P) {x : Sites d L} {f : TJConf (Sites d L) → H}
    (hx : Exclusion.siteWt f x = 0) :
    Exclusion.siteWt (readWave d τ P s f) x = 0 := by
  have h := lemma_8_2_wave_nsq_eq d hτ hP (vacancyWave x f)
  simp only [readWave_vacancyWave, nsq_vacancyWave, hx] at h
  exact le_antisymm ((Finset.single_le_sum
    (f := fun s => Exclusion.siteWt (readWave d τ P s f) x)
    (fun _ _ => Crude.siteWt_nonneg _ x) (Finset.mem_univ s)).trans_eq h)
    (Crude.siteWt_nonneg _ x)

/-- One pointwise estimate for the local and the cutoff-weighted leakage. -/
theorem sum_outside_siteWt_le (hτ : 0 < τ) (hl : 1 ≤ l)
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hcard : ∀ D ∈ P, l ^ d.toNat ≤ D.card)
    (hdiam : ∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l)
    (x : Sites d L) (f : TJConf (Sites d L) → H)
    (hcover : Exclusion.siteWt f x ≠ 0 → x ∈ P.biUnion id)
    (Ω : ReadOutcome d L τ P → Region d L) (hΩ : KeepsLow f Ω) :
    τ * (∑ s : ReadOutcome d L τ P,
      if x ∉ Ω s then Exclusion.siteWt (readWave d τ P s f) x else 0) ≤
      (1 / (2 * (l:ℝ)^d.toNat)) * nearSinglets (2*l) x f := by
  by_cases hx : Exclusion.siteWt f x = 0
  · simp only [fun s => siteWt_readWave_of_zero hτ hP s hx, ite_self,
      Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (nearSinglets_nonneg ..)
  obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp (hcover hx)
  let i : ↥P := ⟨D,hD⟩
  have hle (s : ReadOutcome d L τ P) :
      (if x ∉ Ω s then Exclusion.siteWt (readWave d τ P s f) x else 0) ≤
      (if isLowWindow (s i) = false then Exclusion.siteWt (readWave d τ P s f) x else 0) := by
    by_cases ho : x ∈ Ω s
    · rw [ite_eq_right (not_not.mpr ho)]
      split
      · exact Crude.siteWt_nonneg ..
      · exact le_rfl
    have hh : isLowWindow (s i) = false := by
      cases he : isLowWindow (s i) with
      | false => rfl
      | true =>
        exfalso
        apply ho
        apply hΩ s x hx
        refine Finset.mem_biUnion.mpr ⟨D,Finset.mem_filter.mpr ⟨hD,?_⟩,hxD⟩
        rw [extendWindow_mem s hD]
        exact he
    rw [ite_eq_left ho, ite_eq_left hh]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hle s) hτ.le).trans
    ((tau_mul_sum_high_siteWt_le d hτ hP i x hxD f).trans ?_)
  have hc : (l:ℝ)^d.toNat ≤ (D.card:ℝ) := by exact_mod_cast hcard D hD
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have he := singlets_vacancyWave_le_near D x (hdiam D hD x hxD) f
  have hn := div_nonneg (nearSinglets_nonneg (2*l) x f) (by norm_num : (0:ℝ) ≤ 2)
  exact (div_le_div₀ hn he (by positivity) hc).trans_eq (by ring)

/-- A local estimate with no error from finite phase resolution. Coverage is
only needed at sites of positive input weight in A. -/
theorem local_leakage_of_mask (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l : ℕ} [NeZero L] {τ r : ℝ}
      {P : Finset (Region d L)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
    0 < τ → 1 ≤ l → 20 * (2*l + 2) ≤ L → (loopLen d.toNat (2*l) : ℝ) ≤ r →
    (P : Set (Region d L)).PairwiseDisjoint id →
    (∀ D ∈ P, l ^ d.toNat ≤ D.card) →
    (∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l) →
    ∀ (A : Region d L) (f : TJConf (Sites d L) → H),
    (∀ x ∈ A, Exclusion.siteWt f x ≠ 0 → x ∈ P.biUnion id) →
    ∀ Ω : ReadOutcome d L τ P → Region d L, KeepsLow f Ω →
    (∑ s : ReadOutcome d L τ P, occupation d (A \ Ω s) (readWave d τ P s f)) ≤
      C / τ * (l:ℝ)^2 * kinetic d (thicken d r A) f := by
  obtain ⟨C,hC,hloop⟩ := Outside.local_plaquette_transport d
  refine ⟨C * (2:ℝ)^(d.toNat+1), by positivity, ?_⟩
  intro L l _ τ r P H _ _ hτ hl hL hr hP hcard hdiam A f hcover Ω hΩ
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hstep := Finset.sum_le_sum fun x hx =>
    sum_outside_siteWt_le hτ hl hP hcard hdiam x f (hcover x hx) Ω hΩ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hstep
  have hocc (s : ReadOutcome d L τ P) :
      occupation d (A \ Ω s) (readWave d τ P s f) =
        ∑ x ∈ A, if x ∉ Ω s then Exclusion.siteWt (readWave d τ P s f) x else 0 := by
    rw [Crude.occupation_eq_sum_siteWt, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp [Finset.mem_sdiff]
  simp_rw [hocc]
  rw [Finset.sum_comm]
  apply le_of_mul_le_mul_left _ hτ
  refine hstep.trans ((mul_le_mul_of_nonneg_left
    (hloop L (2*l) A f (by omega) hL hr) (by positivity)).trans_eq ?_)
  push_cast
  rw [mul_pow, pow_add, pow_add (2:ℝ) d.toNat 1, pow_one]
  field_simp
  ring

theorem local_leakage (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l : ℕ} [NeZero L] {τ r : ℝ}
      {P : Finset (Region d L)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
    0 < τ → 1 ≤ l → 20 * (2*l + 2) ≤ L → (loopLen d.toNat (2*l) : ℝ) ≤ r →
    (P : Set (Region d L)).PairwiseDisjoint id → P.biUnion id = Finset.univ →
    (∀ D ∈ P, l ^ d.toNat ≤ D.card) →
    (∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l) →
    ∀ (A : Region d L) (f : TJConf (Sites d L) → H),
    (∑ s : ReadOutcome d L τ P,
      occupation d (A \ lowExchangeRegion P s) (readWave d τ P s f)) ≤
      C / τ * (l:ℝ)^2 * kinetic d (thicken d r A) f := by
  obtain ⟨C,hC,h⟩ := local_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro L l _ τ r P H _ _ hτ hl hL hr hP hcover hcard hdiam A f
  exact h hτ hl hL hr hP hcard hdiam A f (fun _ _ _ => by rw [hcover]; exact Finset.mem_univ _)
    (lowExchangeRegion P) (fun _ _ _ hx => hx)

end WeakExchange.Reading
