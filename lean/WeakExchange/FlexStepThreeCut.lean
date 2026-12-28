-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the Step 3c truncation inequality in OutsideCells to the rectangular mesh pairs.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRaw
public import WeakExchange.OutsideCells
import all WeakExchange.OutsideCells
import Mathlib

/-! # The cutoff price for a rectangular mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable [Mesh] {L l : ℕ} [NeZero L]

/-- **Step 3c (`Pair.qbar` truncation from `rawPair` to `truncPair` in 3D):**
For every `δ' > 0`, replacing `rawPair` by `truncPair` on `Ω` inside `scalePair · ϕ hϕ`
increases `Pair.qbar` by at most a factor `1 + δ'` plus `12 (1 + 1 / δ') (R / W.s)²` times
the weighted hole trace of `rawPair` on `Ωᶜ`. -/
theorem qbar_scalePair_truncPair_le_rawPair (W : Window) (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (v : Sites .d3 L) (Ω : Region .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ) (ω : Sites .d3 L → Label (Sites .d3 L))
    (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    (scalePair (truncPair .d3 L l v Ω φ ω) ϕ hϕ).qbar W R Finset.univ ≤
      (1 + δ') * (scalePair (rawPair .d3 L l v φ ω) ϕ hϕ).qbar W R Finset.univ +
        12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (scalePair (rawPair .d3 L l v φ ω) ϕ hϕ).localTrace Ωᶜ := by
  let p₀ := scalePair (rawPair .d3 L l v φ ω) ϕ hϕ
  let p₁ := scalePair (truncPair .d3 L l v Ω φ ω) ϕ hϕ
  have hF : ∀ (z : Sites .d3 L) (j : Fin 2) (k : Orb .d3 L),
      p₁.F (z, j) k = if z ∈ Ω then p₀.F (z, j) k else 0 := by
    intro z j k
    dsimp only [p₁, p₀]
    rw [scalePair_F_apply, scalePair_F_apply]
    unfold truncPair Pair.truncate Pair.multiplier regionInd
    simp only [Matrix.diagonal_mul]
    by_cases hz : z ∈ Ω <;> simp [hz]
  have hline : ∀ (z : Sites .d3 L) (u : Spinor),
      sq2 (p₁.line z *ᵥ u) ≤ sq2 (p₀.line z *ᵥ u) := by
    intro z u
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have hl₁ : p₁.line z = if z ∈ Ω then rankOneProj (labelSpinor .d3 L l v ω z) else 0 := by
      simp [p₁, Pair.line, hd, Pair.siteP]
    have hl₀ : p₀.line z = rankOneProj (labelSpinor .d3 L l v ω z) := by
      simp [p₀, Pair.line, hd, Pair.siteP]
    rw [hl₁, hl₀]
    by_cases hz : z ∈ Ω
    · simp [hz]
    · simp only [hz, ↓reduceIte, Matrix.zero_mulVec]
      have h0 : sq2 (0 : Spinor) = 0 := by simp [sq2]
      rw [h0]
      exact HubbardTexture.sq2_nonneg _
  have hbf_le : ∀ (x y : Sites .d3 L) (u : Spinor),
      p₁.bondForm W x y u ≤ p₀.bondForm W x y u := by
    intro x y u
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    unfold Pair.bondForm
    simp only [hd, false_and, ↓reduceIte]
    have hc : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hline x u) (hline y u)) hc)
  have hbf_young : ∀ (x y : Sites .d3 L) (u r : Spinor),
      p₀.bondForm W x y (u + r) ≤
        (1 + δ') * p₀.bondForm W x y u + (1 + 1 / δ') * sq2 r := by
    intro x y u r
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have hexp : ∀ w : Spinor, p₀.bondForm W x y w =
        W.α * sq2 w + (1 - W.α) / 2 *
          (sq2 (p₀.line x *ᵥ w) + sq2 (p₀.line y *ᵥ w)) := by
      intro w; unfold Pair.bondForm; simp [hd]
    have hy0 := sq2_add_young hδ' u r
    have hyx : sq2 (p₀.line x *ᵥ (u + r)) ≤
        (1 + δ') * sq2 (p₀.line x *ᵥ u) + (1 + 1 / δ') * sq2 (p₀.line x *ᵥ r) := by
      rw [Matrix.mulVec_add]; exact sq2_add_young hδ' _ _
    have hyy : sq2 (p₀.line y *ᵥ (u + r)) ≤
        (1 + δ') * sq2 (p₀.line y *ᵥ u) + (1 + 1 / δ') * sq2 (p₀.line y *ᵥ r) := by
      rw [Matrix.mulVec_add]; exact sq2_add_young hδ' _ _
    have hα0 : 0 ≤ W.α := W.elliptic.le
    have hc : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
    have hstep1 : p₀.bondForm W x y (u + r) ≤
        (1 + δ') * p₀.bondForm W x y u + (1 + 1 / δ') * p₀.bondForm W x y r := by
      rw [hexp (u + r), hexp u, hexp r]
      nlinarith [mul_le_mul_of_nonneg_left hy0 hα0,
        mul_le_mul_of_nonneg_left (add_le_add hyx hyy) hc]
    exact hstep1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (p₀.bond_bounds W x y r).2 (show 0 ≤ 1 + 1 / δ' by positivity)))
  let g : Sites .d3 L → Orb .d3 L → Spinor :=
    fun z k j => if z ∈ Ω then 0 else -p₀.F (z, j) k
  have hg_sum : ∀ z : Sites .d3 L,
      ∑ k : Orb .d3 L, sq2 (g z k) =
        if z ∈ Ω then 0 else ∑ i : Fin 2, (p₀.Γ (z, i) (z, i)).re := by
    intro z
    by_cases hz : z ∈ Ω
    · simp [g, hz, sq2]
    · simp only [hz, ↓reduceIte]
      have heq : ∀ k : Orb .d3 L, sq2 (g z k) = sq2 (fun j => p₀.F (z, j) k) := fun k => by
        unfold sq2; refine Finset.sum_congr rfl fun j _ => by simp [g, hz]
      simp_rw [heq]
      exact p₀.row_identity z
  have hshift_each : ∀ (a : Fin Dim.d3.toNat) (t : ℕ), W.s ≤ t →
      p₁.shifted Finset.univ R (p₁.bondForm W) a t ≤
        (1 + δ') * p₀.shifted Finset.univ R (p₀.bondForm W) a t +
          4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
    intro a t ht
    let S : Sites .d3 L := Pi.single a (t : ZMod L)
    have hdelta : ∀ (x : Sites .d3 L) (k : Orb .d3 L),
        p₁.deltaColumn x (x + S) k =
          p₀.deltaColumn x (x + S) k + (g (x + S) k - g x k) := by
      intro x k; ext j
      simp only [Pair.deltaColumn, Pi.add_apply, Pi.sub_apply, hF, g]
      by_cases hx : x ∈ Ω <;> by_cases hy : x + S ∈ Ω
      · simp [hx, hy]
      · simp [hx, hy]; ring
      · simp [hx, hy]
      · simp [hx, hy]
    have hpoint : ∀ x : Sites .d3 L,
        ∑ k : Orb .d3 L, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) ≤
        (1 + δ') * (∑ k : Orb .d3 L, p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k)) +
          (1 + 1 / δ') *
            (2 * (if x + S ∈ Ω then 0 else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) +
             2 * (if x ∈ Ω then 0 else ∑ i, (p₀.Γ (x, i) (x, i)).re)) := by
      intro x
      calc
        ∑ k, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k)
          ≤ ∑ k, p₀.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) :=
            Finset.sum_le_sum fun k _ => hbf_le x (x + S) _
        _ ≤ ∑ k, ((1 + δ') * p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k) +
              (1 + 1 / δ') * (2 * sq2 (g (x + S) k) + 2 * sq2 (g x k))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hdelta x k]
            exact (hbf_young x (x + S) _ _).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (sq2_sub_le_two _ _) (show 0 ≤ 1 + 1 / δ' by positivity)))
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum, hg_sum]
    have hsum_x := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
    have htr_sum :
        ∑ x : Sites .d3 L,
          (2 * (if x + S ∈ Ω then 0 else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) +
           2 * (if x ∈ Ω then 0 else ∑ i, (p₀.Γ (x, i) (x, i)).re)) =
        4 * p₀.localTrace Ωᶜ := by
      have hone : ∑ x : Sites .d3 L,
          (if x ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x, i) (x, i)).re) = p₀.localTrace Ωᶜ := by
        unfold Pair.localTrace
        have hite : ∀ x : Sites .d3 L,
            (if x ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x, i) (x, i)).re) =
              if x ∈ Ωᶜ then ∑ i, (p₀.Γ (x, i) (x, i)).re else 0 := fun x => by
          by_cases hx : x ∈ Ω <;> simp [hx]
        simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      have hshift_S : ∑ x : Sites .d3 L,
          (if x + S ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) =
          p₀.localTrace Ωᶜ :=
        (Equiv.sum_comp (Equiv.addRight S)
          (fun z => if z ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (z, i) (z, i)).re)).trans hone
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift_S, hone]
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htr_sum] at hsum_x
    have hs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
    have hst : (W.s : ℝ) ≤ t := by exact_mod_cast ht
    have hR_t : (R / (t : ℝ)) ^ 2 ≤ (R / (W.s : ℝ)) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (pow_le_pow_left₀ hs_pos.le hst 2)
    have htr_nn : 0 ≤ p₀.localTrace Ωᶜ :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp (p₀.positive.diag_nonneg (i := (x, i)))).1
    have hmul := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    have hr_le : (R / (t : ℝ)) ^ 2 * ((1 + 1 / δ') * (4 * p₀.localTrace Ωᶜ)) ≤
        4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
      have h1 := mul_le_mul_of_nonneg_right hR_t
        (show 0 ≤ (1 + 1 / δ') * (4 * p₀.localTrace Ωᶜ) by positivity)
      linarith
    unfold Pair.shifted
    simp only [Finset.mem_univ, ↓reduceIte]
    change (R / (t : ℝ)) ^ 2 *
        ∑ x : Sites .d3 L, ∑ k : Orb .d3 L, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) ≤
      (1 + δ') * ((R / (t : ℝ)) ^ 2 *
        ∑ x : Sites .d3 L, ∑ k : Orb .d3 L, p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k)) +
        4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ
    linarith
  unfold Pair.qbar
  have ha_each : ∀ a : Fin Dim.d3.toNat,
      HubbardFerro.scaleAvg W.n W.s (p₁.shifted Finset.univ R (p₁.bondForm W) a) ≤
        (1 + δ') * HubbardFerro.scaleAvg W.n W.s (p₀.shifted Finset.univ R (p₀.bondForm W) a) +
          4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
    intro a
    change HubbardTexture.scaleAvg W.n W.s _ ≤
      (1 + δ') * HubbardTexture.scaleAvg W.n W.s _ + _
    rw [← HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ => hshift_each a t htlo
  have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Dim.d3.toNat)))
    fun a _ => ha_each a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_a
  have hd3 : (Dim.d3.toNat : ℝ) = 3 := rfl
  rw [hd3] at hsum_a
  linarith

end WeakExchange.Flex
