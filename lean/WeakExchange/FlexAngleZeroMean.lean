-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the mesh-dependent results of HubbardTexture.Angle.ZeroMean to rectangular partitions.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexAngleDefs
import all HubbardTexture.Angle.ZeroMean
public import HubbardTexture.Angle.Defs
import all HubbardDoping.Spin.Wall
import all HubbardDoping.Spin.Weights

/-! # The sum over one flipped spin vanishes (Lemma 6.2) -/

@[expose] public section

noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate Matrix

variable [Mesh]

open Classical in
/-- **Lemma 6.2** for the amplitudes. -/
theorem zero_mean {L : ℕ} [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) (y : T3 L) (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v y)
    (hB : 2 * (ω (cellIdx l v y)).2.card + 2 ≤ (fullCell l v (cellIdx l v y)).card) :
    ∑ s, (if cellIdx l v s = cellIdx l v y ∧ ¬Flipped l v ω s then amplAt l v Y g (addFlip l v ω s) y else 0) = 0 := by
  classical
  let I : T3 L := cellIdx l v y
  let D : Finset (T3 L) := fullCell l v I
  let A : Finset (T3 L) := cellSites (cellIdx l v) (insert y Y) I
  let B : Finset (T3 L) := (ω I).2
  let F : T3 L → ℂ := fun s =>
    ampl (cellIdx l v) (insert y Y)
      (Function.update ω I ((ω I).1, insert s B)) (g y)
  have hA : A = D.erase y := by
    ext s
    simp only [A, D, cellSites, fullCell, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, not_or, Finset.mem_erase]
    constructor
    · rintro ⟨hs, hne, _⟩
      exact ⟨hne, hs⟩
    · rintro ⟨hne, hs⟩
      refine ⟨hs, hne, ?_⟩
      intro hsY
      exact (hY s hsY) hs
  have hyD : y ∈ D := by
    simp [D, fullCell, I]
  have hB' : 2 * B.card + 2 ≤ D.card := hB
  have hcard : A.card + 1 = D.card := by
    rw [hA, Finset.card_erase_of_mem hyD]
    omega
  have hc : 2 * B.card < A.card := by
    omega
  have hyA : y ∉ A := by
    rw [hA]
    simp
  have hsub : A \ B ⊆ D \ B := by
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsB⟩
    rw [hA] at hsA
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hsA).2, hsB⟩
  have hsumsmall : (∑ s ∈ A \ B, F s) = 0 := by
    apply zeroMean_sum_ampl_update (cellIdx l v) (insert y Y) ω (g y) I
      (A \ B) (fun s => ((ω I).1, insert s B))
    intro σ
    exact zeroMean_sum_cellVec_insert A (ω I).1 B hc σ
  have hsum : (∑ s ∈ D \ B, F s) = ∑ s ∈ A \ B, F s := by
    symm
    apply Finset.sum_subset hsub
    intro s hsD hns
    have hsy : s = y := by
      by_contra hne
      apply hns
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hsD).2⟩
      rw [hA]
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hsD).1⟩
    subst s
    dsimp only [F]
    apply zeroMean_ampl_zero_of_not_subset
      (cellIdx l v) (insert y Y)
      (Function.update ω I ((ω I).1, insert y B)) (g y) I
    simp only [Function.update_self]
    change ¬insert y B ⊆ A
    intro hsub'
    exact hyA (hsub' (by simp))
  have hset :
      (Finset.univ.filter fun s : T3 L =>
        cellIdx l v s = I ∧ ¬Flipped l v ω s) = D \ B := by
    ext s
    simp only [D, fullCell, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hf⟩
      exact ⟨hs, by simpa only [Flipped, hs, B] using hf⟩
    · rintro ⟨hs, hf⟩
      exact ⟨hs, by simpa only [Flipped, hs, B] using hf⟩
  calc
    _ = ∑ s ∈ D \ B, F s := by
      change (∑ s, if cellIdx l v s = I ∧ ¬Flipped l v ω s then
        amplAt l v Y g (addFlip l v ω s) y else 0) = _
      rw [← Finset.sum_filter, hset]
      apply Finset.sum_congr rfl
      intro s hs
      have hsD : s ∈ D := (Finset.mem_sdiff.mp hs).1
      have hsc : cellIdx l v s = I := by
        simpa only [D, fullCell, Finset.mem_filter,
          Finset.mem_univ, true_and] using hsD
      simp only [amplAt, addFlip, hsc, F, B]
    _ = ∑ s ∈ A \ B, F s := hsum
    _ = 0 := hsumsmall

end WeakExchange.Flex
