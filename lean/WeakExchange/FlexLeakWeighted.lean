-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLeakWeight
import Mathlib

/-! # The smooth weighted leakage estimate with a spatial cutoff -/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardCoexistence.Phys.Plaquette Outside
open scoped Classical

variable {d : Dim} {L l : ℕ} [NeZero L] {τ : ℝ} {P : Finset (Region d L)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Insert the cutoff only after taking the expectation over the windows. -/
theorem weighted_leakage_le_near (hτ : 0 < τ) (hl : 1 ≤ l)
    (hP : (P : Set (Region d L)).PairwiseDisjoint id)
    (hcard : ∀ D ∈ P, l ^ d.toNat ≤ D.card)
    (hdiam : ∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l)
    (ϕ : Sites d L → ℝ) (f : TJConf (Sites d L) → H)
    (hcover : ∀ x, ϕ x ≠ 0 → Exclusion.siteWt f x ≠ 0 → x ∈ P.biUnion id)
    (Ω : ReadOutcome d L τ P → Region d L) (hΩ : KeepsLow f Ω) :
    τ * (∑ s : ReadOutcome d L τ P, ∑ x ∈ (Ω s)ᶜ,
      ϕ x ^ 2 * Exclusion.siteWt (readWave d τ P s f) x) ≤
      (1 / (2 * (l:ℝ)^d.toNat)) * ∑ x, ϕ x ^ 2 * nearSinglets (2*l) x f := by
  have eq (s : ReadOutcome d L τ P) :
      (∑ x ∈ (Ω s)ᶜ, ϕ x ^ 2 * Exclusion.siteWt (readWave d τ P s f) x) =
        ∑ x, ϕ x ^ 2 * (if x ∉ Ω s then Exclusion.siteWt (readWave d τ P s f) x else 0) := by
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp
  simp_rw [eq]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : ϕ x = 0
  · simp [h]
  rw [← Finset.mul_sum, mul_left_comm, mul_left_comm (1 / (2 * (l:ℝ)^d.toNat))]
  exact mul_le_mul_of_nonneg_left
    (sum_outside_siteWt_le hτ hl hP hcard hdiam x f (hcover x h) Ω hΩ) (sq_nonneg _)

lemma normalized_offset_count (d : Dim) (hl : 1 ≤ l) {K : ℝ} (hK : 0 ≤ K) :
    (1 / (2 * (l:ℝ)^d.toNat)) *
        ((2 * (↑(2*l : ℕ) : ℝ) + 1)^d.toNat * (2 * (d.toNat:ℝ) * K)) ≤
      (5:ℝ)^d.toNat * (d.toNat:ℝ) * K := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0:ℝ) < l := by linarith
  have h : 2 * (↑(2*l : ℕ) : ℝ) + 1 ≤ 5 * (l:ℝ) := by push_cast; linarith
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h d.toNat)
      (by positivity : 0 ≤ 2 * (d.toNat:ℝ) * K))
    (by positivity : 0 ≤ 1 / (2 * (l:ℝ)^d.toNat))).trans_eq ?_
  rw [mul_pow]
  field_simp

private lemma sweep_bound {m n L K O R lip : ℝ}
    (hn : 0 ≤ n) (hR : 0 < R)
    (hK : 0 ≤ K) (hO : 0 ≤ O) (hnm : n ≤ m * L) :
    3 * n^2 * ((3/R^2)*K + 4*(n*lip)^2*O) ≤
      (9*m^2 + 12*m^4) * ((L/R)^2*K + L^4 * lip^2 * O) := by
  have h1 := pow_le_pow_left₀ hn hnm 2
  have h2 := pow_le_pow_left₀ hn hnm 4
  calc
    _ = 9*n^2*(K/R^2) + 12*n^4*(lip^2*O) := by ring
    _ ≤ 9*(m*L)^2*(K/R^2) + 12*(m*L)^4*(lip^2*O) := by gcongr
    _ = 9*m^2*((L/R)^2*K) + 12*m^4*(L^4*lip^2*O) := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- In both dimensions the error involves only the original kinetic energy
and the occupation in a loop-length enlargement of the cutoff support. -/
theorem weighted_leakage_of_mask (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l : ℕ} [NeZero L] {τ r R lip : ℝ}
      {P : Finset (Region d L)},
    0 < τ → 1 ≤ l → 20 * (2*l + 2) ≤ L → (loopLen d.toNat (2*l) : ℝ) ≤ r →
    0 < R → 0 ≤ lip →
    (P : Set (Region d L)).PairwiseDisjoint id →
    (∀ D ∈ P, l ^ d.toNat ≤ D.card) →
    (∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l) →
    ∀ (A : Region d L) (ϕ : Sites d L → ℝ) (f : Wave d L),
    (∀ x, ϕ x ≠ 0 → x ∈ A) →
    (∀ x y, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    (∀ x, ϕ x ≠ 0 → Exclusion.siteWt f x ≠ 0 → x ∈ P.biUnion id) →
    ∀ Ω : ReadOutcome d L τ P → Region d L, KeepsLow f Ω →
    (∑ s : ReadOutcome d L τ P, ∑ x ∈ (Ω s)ᶜ,
      ϕ x ^ 2 * Exclusion.siteWt (readWave d τ P s f) x) ≤
      C / τ * ((l:ℝ)/R)^2 * weightedKinetic d R ϕ f +
      C / τ * (l:ℝ)^4 * lip^2 * occupation d (thicken d r A) f := by
  let m := 8 * ((d.toNat:ℝ) + 2)
  let K₀ := (5:ℝ)^d.toNat * (d.toNat:ℝ)
  have hd : 0 < d.toNat := by cases d <;> decide
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  have hm : 0 < m := by unfold m; positivity
  refine ⟨K₀ * (9*m^2 + 12*m^4), by positivity, ?_⟩
  intro L l _ τ r R lip P hτ hl hL hr hR hlip0 hP hcard hdiam A ϕ f hsupp hlip hcover Ω hΩ
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hn : (loopLen d.toNat (2*l) : ℝ) ≤ m * (l:ℝ) := by
    unfold m loopLen
    push_cast
    nlinarith [show (0:ℝ) ≤ d.toNat by positivity]
  have hK := weightedKinetic_nonneg (d := d) R ϕ f
  have hO : 0 ≤ occupation d (thicken d r A) f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hs := sweep_bound (Nat.cast_nonneg _) hR hK hO hn (lip := lip)
  apply le_of_mul_le_mul_left _ hτ
  refine (weighted_leakage_le_near hτ hl hP hcard hdiam ϕ f hcover Ω hΩ).trans ?_
  refine (mul_le_mul_of_nonneg_left (weighted_nearSinglets hL A hr hR hlip0 ϕ hsupp hlip f)
    (by positivity)).trans ?_
  refine (normalized_offset_count d hl (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left hs hK₀.le).trans_eq (by field_simp)

theorem weighted_leakage (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l : ℕ} [NeZero L] {τ r R lip : ℝ}
      {P : Finset (Region d L)},
    0 < τ → 1 ≤ l → 20 * (2*l + 2) ≤ L → (loopLen d.toNat (2*l) : ℝ) ≤ r →
    0 < R → 0 ≤ lip →
    (P : Set (Region d L)).PairwiseDisjoint id → P.biUnion id = Finset.univ →
    (∀ D ∈ P, l ^ d.toNat ≤ D.card) →
    (∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, torusMaxDist x y ≤ 2*l) →
    ∀ (A : Region d L) (ϕ : Sites d L → ℝ) (f : Wave d L),
    (∀ x, ϕ x ≠ 0 → x ∈ A) →
    (∀ x y, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    (∑ s : ReadOutcome d L τ P, ∑ x ∈ (lowExchangeRegion P s)ᶜ,
      ϕ x ^ 2 * Exclusion.siteWt (readWave d τ P s f) x) ≤
      C / τ * ((l:ℝ)/R)^2 * weightedKinetic d R ϕ f +
      C / τ * (l:ℝ)^4 * lip^2 * occupation d (thicken d r A) f := by
  obtain ⟨C,hC,h⟩ := weighted_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro L l _ τ r R lip P hτ hl hL hr hR hlip0 hP hcover hcard hdiam A ϕ f hsupp hlip
  exact h hτ hl hL hr hR hlip0 hP hcard hdiam A ϕ f hsupp hlip
    (fun _ _ _ => by rw [hcover]; exact Finset.mem_univ _) (lowExchangeRegion P) (fun _ _ _ hx => hx)

end WeakExchange.Reading
