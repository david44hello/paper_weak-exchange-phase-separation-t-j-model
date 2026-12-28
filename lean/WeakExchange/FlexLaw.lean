-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexRaw
public import WeakExchange.FlexSize
public import WeakExchange.SpinRead
import Mathlib

/-! # Complete smooth exchange readings with a spatial mask -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder
open WeakExchange.Outside

variable [Mesh]

variable {d : Dim} {L l : ℕ} [NeZero L] {τ : ℝ}

/-- The actual cells of the partition, excluding unused labels. -/
def parts (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L) : Finset (Region d L) :=
  (Finset.univ.image (cellIdx l v)).image (fullCell l v)

lemma mem_parts (v : Sites d L) {D : Region d L} :
    D ∈ parts d L l v ↔ ∃ x, fullCell l v (cellIdx l v x) = D := by
  simp [parts,Finset.image_image]

lemma parts_disjoint (v : Sites d L) : (parts d L l v : Set (Region d L)).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨x,rfl⟩ := (mem_parts v).mp hA
  obtain ⟨y,rfl⟩ := (mem_parts v).mp hB
  exact Finset.disjoint_left.mpr fun z hx hy => hne (congrArg (fullCell l v)
    ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))

lemma parts_card (hl : 1 ≤ l) (hL : l ≤ L) (v : Sites d L) :
    ∀ D ∈ parts d L l v, l ^ d.toNat ≤ D.card := by
  intro D hD
  obtain ⟨x,rfl⟩ := (mem_parts v).mp hD
  exact (card_fullCell l hl hL v x).1

lemma parts_cover (v : Sites d L) (x : Sites d L) : x ∈ (parts d L l v).biUnion id :=
  Finset.mem_biUnion.mpr ⟨_, (mem_parts v).mpr ⟨x,rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

abbrev Outcome (d : Dim) (L l : ℕ) [NeZero L] (τ : ℝ) (v : Sites d L) :=
  Reading.ReadOutcome d L τ (parts d L l v)

def readWave (d : Dim) (L l : ℕ) [NeZero L] (τ : ℝ) (v : Sites d L)
    (_Z : Region d L) (s : Outcome d L l τ v) (f : Wave d L) :=
  Reading.readWave d τ (parts d L l v) s (fun η => (f η : ℂ))

/-- The mask is imposed on the classification, leaving every measured state unchanged. -/
def lowExchangeRegion (d : Dim) (L l : ℕ) [NeZero L] (τ : ℝ) (v : Sites d L)
    (Z : Region d L) (s : Outcome d L l τ v) : Region d L :=
  Reading.lowExchangeRegion (parts d L l v) s ∩ Z

abbrev Observable (d : Dim) (L l : ℕ) [NeZero L] (τ : ℝ) :=
  (v : Sites d L) → Outcome d L l τ v → (Sites d L → Label (Sites d L)) → ℝ

def labelMean (d : Dim) (L l : ℕ) [NeZero L] (τ : ℝ) (π : Law (Sites d L))
    (Z : Region d L) (f : Wave d L) (F : Observable d L l τ) : ℝ :=
  π.mean fun v =>
    ∑ s : Outcome d L l τ v,
      ∫ ω, spinLabelWeight d L l v (readWave d L l τ v Z s f) ω * F v s ω
        ∂allMeasure (Sites d L) (Sites d L)

def SummableLabel (l : ℕ) (τ : ℝ) (Z : Region d L) (f : Wave d L) (F : Observable d L l τ) : Prop :=
  ∀ v s, Integrable (fun ω => spinLabelWeight d L l v (readWave d L l τ v Z s f) ω * F v s ω)
    (allMeasure (Sites d L) (Sites d L))

end WeakExchange.Flex
