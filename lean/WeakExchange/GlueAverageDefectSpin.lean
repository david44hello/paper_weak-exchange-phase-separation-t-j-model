-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectRead
import Mathlib

/-! # Equivariance of the coherent spin-label resolution under relabelling -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

open HubbardDoping.Spin
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] (e : V ≃ V)

def cfg (e : V ≃ V) : Cfg V ≃ Cfg V := e.arrowCongr (Equiv.refl _)

omit [Fintype V] [DecidableEq V] in
@[simp] lemma cfg_eq (σ : Cfg V) (x : V) : cfg e σ (e x) = σ x := by simp [cfg]

def pullOp : Op V →⋆ₐ[ℝ] Op V where
  toFun M := fun σ τ => M (cfg e σ) (cfg e τ)
  map_one' := by ext σ τ; simp [Matrix.one_apply,(cfg e).injective.eq_iff]
  map_mul' M N := by
    funext σ τ
    simp only [Matrix.mul_apply]
    exact ((cfg e).sum_comp fun ρ => M (cfg e σ) ρ * N ρ (cfg e τ)).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by ext σ τ; simp [Matrix.algebraMap_matrix_apply,(cfg e).injective.eq_iff]
  map_star' _ := rfl

lemma spinA_cov (A : Finset V) (j : Fin 3) :
    pullOp e (spinA (A.map e.toEmbedding) j) = spinA A j := by
  funext σ τ
  change (spinA _ j) (cfg e σ) (cfg e τ) = _
  simp only [spinA,Matrix.sum_apply,Finset.sum_map,Equiv.toEmbedding_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (∀ y, y ≠ e x → cfg e σ y = cfg e τ y) ↔ (∀ y, y ≠ x → σ y = τ y) := by
    rw [e.surjective.forall]
    simp [e.injective.eq_iff]
  simp only [siteOp,Matrix.of_apply,he,cfg_eq]

lemma proj_cov (A : Finset V) (k : ℕ) :
    pullOp e (spinProj (A.map e.toEmbedding) k) = spinProj A k := by
  have hc : Continuous (pullOp e) :=
    continuous_matrix fun σ τ => continuous_id.matrix_elem (cfg e σ) (cfg e τ)
  have hM := totSq_isSelfAdjoint (A.map e.toEmbedding)
  have ht : pullOp e (totSq (A.map e.toEmbedding)) = totSq A := by
    simp only [totSq,map_sum,map_mul,spinA_cov]
  unfold spinProj specProj
  rw [StarAlgHom.map_cfc _ _ _ (Matrix.finite_real_spectrum.continuousOn _) hc hM
    (hM.map (pullOp e)), ht]

def pushLabel (e : V ≃ V) (p : Label V) : Label V := (p.1,p.2.map e.toEmbedding)

omit [Fintype V] in
lemma prod_cov (A : Finset V) (p : Label V) (σ : Cfg V) :
    prodVec (A.map e.toEmbedding) (dirVec p.1) (p.2.map e.toEmbedding) (cfg e σ) =
      prodVec A (dirVec p.1) p.2 σ := by
  have he (x : V) : e x ∈ p.2.map e.toEmbedding ↔ x ∈ p.2 := Finset.mem_map' e.toEmbedding
  simp only [prodVec,Finset.prod_map,flipVec,he,Equiv.toEmbedding_apply,cfg_eq]

lemma vec_cov (A : Finset V) (p : Label V) (σ : Cfg V) :
    cellVec (A.map e.toEmbedding) (pushLabel e p) (cfg e σ) = cellVec A p σ := by
  classical
  simp only [cellVec,pushLabel,Finset.map_subset_map,Finset.card_map]
  split
  · simp only [Pi.smul_apply,Matrix.mulVec,dotProduct]
    congr 1
    conv_lhs => rw [← (cfg e).sum_comp]
    refine Finset.sum_congr rfl fun ρ _ => congrArg₂ (· * ·) ?_ (prod_cov e A p ρ)
    exact congrFun (congrFun (proj_cov e A _) σ) ρ
  · rfl

end WeakExchange.GlueAverage.Defect
