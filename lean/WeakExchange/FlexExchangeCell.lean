-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.Outside for smooth exchange readings on actual cells.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexExchangeGeometry
public import WeakExchange.FlexMeanLaw
public import WeakExchange.FlexSinglet
public import WeakExchange.Outside
import Mathlib

/-! # Averaged exchange on one whole cell -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable [Mesh] {d : Dim} {L l : ℕ} [NeZero L] {τ : ℝ}

/-- Sum the internal singlets over all outcomes, including readings outside the mask. -/
private lemma sum_readWave_cell_singlets (hτ : 0 < τ)
    (v : Sites d L) (Z : Region d L) {D : Region d L} (hD : D ∈ parts d L l v)
    (f : Wave d L) :
    ∑ s : Outcome d L l τ v, singlets d D (readWave d L l τ v Z s f) =
      singlets d D f := by
  unfold readWave
  rw [Reading.sum_readWave_singlets d hτ (parts_disjoint v) ⟨D, hD⟩]
  unfold singlets
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Crossover.qf_singletMat, Crossover.sngl]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · congr 2
    change ‖((f (swapAt e.1 e.2 η) : ℝ) : ℂ) - ((f η : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real]
  · rfl

/-- The low windows cost at most twice the threshold per site. On the remaining
windows the cell fits inside a lattice box, so only its boundary is charged. -/
lemma exchange_fullCell_le (hτ : 0 < τ) (hl : 1 ≤ l) (h4lL : 4 * l + 1 < L)
    (v : Sites d L) (Z : Region d L) {i : Sites d L} (hne : (fullCell l v i).Nonempty)
    (f : Wave d L) :
    ∑ s : Outcome d L l τ v,
      (if fullCell l v i ∈ Reading.lowExchangeCells (parts d L l v) s then
          exchangeDensity d.toNat * ((fullCell l v i).card : ℝ) else 0) *
        nsq (readWave d L l τ v Z s f) -
      (d.toReal * τ * ((fullCell l v i).card : ℝ) +
        ((boundary d L (fullCell l v i)).card : ℝ)) * nsq f ≤
    exchangeDensity d.toNat * ((fullCell l v i).card : ℝ) * nsq f -
      singlets d (fullCell l v i) f := by
  let D := fullCell l v i
  let a := exchangeDensity d.toNat
  have hD : D ∈ parts d L l v := by
    obtain ⟨x, hx⟩ := hne
    exact (mem_parts v).mpr ⟨x, congrArg (fullCell l v) (Finset.mem_filter.mp hx).2⟩
  obtain ⟨c, hbox⟩ := fullCell_subset_latBox hl (by omega) v hne
  have hd : (2 : ℝ) ≤ d.toReal := by
    rw [dim_toReal_eq_nat]
    exact_mod_cast dim_two_le d
  have ha : a / (2 * d.toReal) ≤ 1 := by
    rw [dim_toReal_eq_nat]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  have hsingle (s : Outcome d L l τ v) :
      (if D ∈ Reading.lowExchangeCells (parts d L l v) s then a * (D.card : ℝ) else 0) *
          nsq (readWave d L l τ v Z s f) -
        (d.toReal * τ * (D.card : ℝ) + ((boundary d L D).card : ℝ)) *
          nsq (readWave d L l τ v Z s f) ≤
      a * (D.card : ℝ) * nsq (readWave d L l τ v Z s f) -
        singlets d D (readWave d L l τ v Z s f) := by
    let g := readWave d L l τ v Z s f
    have hg := nsq_nonneg g
    by_cases hlow : D ∈ Reading.lowExchangeCells (parts d L l v) s
    · rw [ite_eq_left hlow]
      have hw := (Finset.mem_filter.mp hlow).2
      rw [Reading.extendWindow_mem s hD] at hw
      have hs : singlets d D g ≤ 2 * τ * (D.card : ℝ) * nsq g :=
        Reading.readWave_singlets_le_two_tau d hτ (parts_disjoint v) s ⟨D, hD⟩ hw
          (fun η => (f η : ℂ))
      have he : 2 * τ * (D.card : ℝ) * nsq g ≤
          (d.toReal * τ * (D.card : ℝ) + ((boundary d L D).card : ℝ)) * nsq g :=
        mul_le_mul_of_nonneg_right
          (le_add_of_le_of_nonneg
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hτ.le)
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hg
      exact sub_le_sub_left (hs.trans he) _
    · rw [ite_eq_right hlow, zero_mul]
      have hs : singlets d D g ≤
          (a * (D.card : ℝ) + ((boundary d L D).card : ℝ)) * nsq g :=
        (singlets_le_of_subset_latBox_nsq d (fun _ => h4lL) hbox g).trans
          (mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_of_le_one_left (Nat.cast_nonneg _) ha)) hg)
      have he : 0 ≤ d.toReal * τ * (D.card : ℝ) * nsq g := by positivity
      change 0 - _ * nsq g ≤ _ * nsq g - singlets d D g
      linarith only [hs, he]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hsingle s
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_readWave_nsq hτ,
    sum_readWave_cell_singlets hτ v Z hD f] at hsum
  exact hsum

end WeakExchange.Flex
