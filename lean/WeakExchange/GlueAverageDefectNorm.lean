-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectPhase
import Mathlib

/-! # The trace norm of a translated cell compression -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

open scoped Matrix ComplexOrder

lemma trace_norm {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι)
    (A B : Matrix ι ι ℂ) (h : ∀ i j, A i j = B (e i) (e j)) :
    Holes.matTraceNorm A = Holes.matTraceNorm B := by
  have he : Aᴴ * A = Matrix.reindex e.symm e.symm (Bᴴ * B) := by
    ext i j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
      Matrix.mul_apply,Matrix.conjTranspose_apply,h]
    exact Equiv.sum_comp e (fun k => star (B k (e i)) * B k (e j))
  have hc : (Aᴴ*A).charpoly = (Bᴴ*B).charpoly := by rw [he,Matrix.charpoly_reindex]
  have ha := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hb := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  have hr := congrArg Polynomial.roots hc
  rw [ha.roots_charpoly_eq_eigenvalues,hb.roots_charpoly_eq_eigenvalues] at hr
  have ht := congrArg (fun s : Multiset ℂ => (s.map (Real.sqrt ∘ Complex.re)).sum) hr
  simp only [Multiset.map_map] at ht
  exact ht

variable {L : ℕ} [NeZero L] {R η : ℝ} {p p' : Pair .d3 L} {r : Sites .d3 L}

lemma trace_move (h : ∀ x y i j, p.Γ (x,i) (y,j) = p'.Γ (r+x,i) (r+y,j))
    (B : Region .d3 L) : p.localTrace B = p'.localTrace (move r B) := by
  simp only [Pair.localTrace,move,Finset.sum_map,Equiv.toEmbedding_apply,tr,Equiv.coe_addLeft,h]

lemma block_move (h : ∀ x y i j, p.Γ (x,i) (y,j) = p'.Γ (r+x,i) (r+y,j))
    (B : Region .d3 L) (χ : Spinor) (R : ℝ) :
    Holes.matTraceNorm (Pair.block (d := .d3) B (p.Γ - Pair.ballKernel .d3 L R χ)) =
    Holes.matTraceNorm (Pair.block (d := .d3) (move r B) (p'.Γ - Pair.ballKernel .d3 L R χ)) := by
  refine trace_norm ((tr r).prodCongr (Equiv.refl _)) _ _ ?_
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp [Pair.block,Pair.ballKernel,tr,mem_move,h,Pi.add_apply]

lemma full_move (h : ∀ x y i j, p.Γ (x,i) (y,j) = p'.Γ (r+x,i) (r+y,j))
    (hχ : ∀ x, p'.χ (r+x) = p.χ x) (Ω B : Region .d3 L) :
    Outside.untruncFull R η Ω p B ↔ Outside.untruncFull R η (move r Ω) p' (move r B) := by
  have hd : move r B \ move r Ω = move r (B \ Ω) := by
    ext y
    obtain ⟨x,rfl⟩ := (tr r).surjective y
    change r+x ∈ _ ↔ r+x ∈ _
    simp
  have hs (u : Spinor) :
      (∑ x ∈ move r B, ∑ j, (blochVec (p'.χ x) j - blochVec u j)^2) =
        ∑ x ∈ B, ∑ j, (blochVec (p.χ x) j - blochVec u j)^2 := by
    simp only [move,Finset.sum_map,Equiv.toEmbedding_apply,tr,Equiv.coe_addLeft,hχ]
  have hc : (move r (B \ Ω)).card = (B \ Ω).card := Finset.card_map (tr r).toEmbedding
  simp only [Outside.untruncFull,hd,hc,hs,block_move h]

lemma empty_move (h : ∀ x y i j, p.Γ (x,i) (y,j) = p'.Γ (r+x,i) (r+y,j))
    (Ω B : Region .d3 L) :
    Outside.untruncEmpty R η Ω p B ↔ Outside.untruncEmpty R η (move r Ω) p' (move r B) := by
  have hi : move r B ∩ move r Ω = move r (B ∩ Ω) := by
    ext y
    obtain ⟨x,rfl⟩ := (tr r).surjective y
    change r+x ∈ _ ↔ r+x ∈ _
    simp
  have hc : (move r (B ∩ Ω)).card = (B ∩ Ω).card := Finset.card_map (tr r).toEmbedding
  simp only [Outside.untruncEmpty,hi,hc,trace_move h]

end WeakExchange.GlueAverage.Defect
