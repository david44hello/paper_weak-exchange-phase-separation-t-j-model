-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLaw
public import WeakExchange.GlueAverageDefectLabel
import Mathlib

/-! # Translating the cells, outcomes and spectral readings of a fixed mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec mkConf holes_mkConf)
open HubbardDoping.Spin
open GlueAverage.Defect (tr move mem_move cfg cfg_eq pullOp push_mk)
open TorusBox

variable [Mesh] {L l : ℕ} [NeZero L] {τ : ℝ}

omit [NeZero L] in
lemma idx_move (r v x : Sites .d3 L) (l : ℕ) :
    cellIdx l (r+v) (r+x) = cellIdx l v x := by
  funext j
  simp [cellIdx]

lemma move_cell (r v i : Sites .d3 L) (l : ℕ) :
    fullCell l (r+v) i = move r (fullCell l v i) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp [fullCell,idx_move]

lemma mem_parts_move (r v : Sites .d3 L) (D : Region .d3 L) :
    move r D ∈ parts .d3 L l (r+v) ↔ D ∈ parts .d3 L l v := by
  rw [mem_parts,mem_parts,(tr r).surjective.exists]
  simp only [tr,Equiv.coe_addLeft,idx_move,move_cell]
  exact exists_congr fun x => (tr r).finsetCongr.injective.eq_iff

/-- Transport an actual mesh cell, independent of any unused mesh indices. -/
def movePart (l : ℕ) (r v : Sites .d3 L) :
    ↥(parts .d3 L l v) ≃ ↥(parts .d3 L l (r+v)) :=
  Equiv.subtypeEquiv (tr r).finsetCongr fun D => (mem_parts_move r v D).symm

/-- Each translated cell receives the spectral window of its preimage. -/
def moveOutcome (l : ℕ) (τ : ℝ) (r v : Sites .d3 L) :
    Outcome .d3 L l τ v ≃ Outcome .d3 L l τ (r+v) :=
  (movePart l r v).arrowCongr (Equiv.refl _)

lemma window_move (r v : Sites .d3 L) (s : Outcome .d3 L l τ v)
    {D : Region .d3 L} (hD : D ∈ parts .d3 L l v) :
    Reading.extendWindow (moveOutcome l τ r v s) (move r D) = Reading.extendWindow s D := by
  rw [Reading.extendWindow_mem _ ((mem_parts_move r v D).mpr hD),
    Reading.extendWindow_mem _ hD]
  change moveOutcome l τ r v s (movePart l r v ⟨D,hD⟩) = _
  simp [moveOutcome]

lemma move_low (r v : Sites .d3 L) (s : Outcome .d3 L l τ v) :
    lowExchangeRegion .d3 L l τ (r+v) Finset.univ (moveOutcome l τ r v s) =
      move r (lowExchangeRegion .d3 L l τ v Finset.univ s) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp only [lowExchangeRegion,Finset.inter_univ,Reading.lowExchangeRegion,
    Finset.mem_biUnion,Reading.lowExchangeCells,Finset.mem_filter,id_eq]
  rw [(tr r).finsetCongr.surjective.exists]
  apply exists_congr
  intro D
  change (_ ∧ Reading.isLowWindow (Reading.extendWindow _ (move r D))) ∧ r+x ∈ move r D ↔ _
  rw [mem_move]
  change (move r D ∈ parts .d3 L l (r+v) ∧ _) ∧ _ ↔ _
  rw [mem_parts_move]
  by_cases hD : D ∈ parts .d3 L l v
  · rw [window_move r v s hD]
  · simp [hD]

section Operators
omit [Mesh]

private lemma pull_pair {V : Type} [Fintype V] [DecidableEq V] (e : V ≃ V) (x y : V) :
    pullOp e (pairOp (e x) (e y)) = pairOp x y := by
  have hs (σ : Cfg V) : swapCfg (e x) (e y) (cfg e σ) = cfg e (swapCfg x y σ) := by
    funext z
    obtain ⟨u,rfl⟩ := e.surjective z
    rw [cfg_eq]
    simp only [swapCfg,Function.comp_apply,Equiv.swap_apply_def,e.injective.eq_iff]
    split_ifs <;> rw [cfg_eq]
  funext σ ρ
  change pairOp _ _ (cfg e σ) (cfg e ρ) = _
  simp only [pairOp,Matrix.of_apply,hs,(cfg e).injective.eq_iff]

lemma pull_exchange (r : Sites .d3 L) (D X : Region .d3 L) :
    pullOp (tr r) (Reading.cellExSpin (torusGraph Dim.d3.toNat L) (move r D) (move r X)) =
      Reading.cellExSpin (torusGraph Dim.d3.toNat L) D X := by
  unfold Reading.cellExSpin
  have hm (x : Sites .d3 L) : tr r x ∈ move r X ↔ x ∈ X := mem_move r x X
  have ha (x y : Sites .d3 L) :
      (torusGraph Dim.d3.toNat L).Adj (tr r x) (tr r y) ↔
        (torusGraph Dim.d3.toNat L).Adj x y := Plaquette.adj_add_iff
  have hd : move r D = D.map (tr r).toEmbedding := rfl
  rw [hd,Finset.card_map]
  have hsmul (z : ℂ) (A : Op (Sites .d3 L)) :
      pullOp (tr r) (z • A) = z • pullOp (tr r) A := rfl
  simp only [hsmul,Finset.sum_map,Equiv.toEmbedding_apply,ha,hm,map_sum,apply_ite (pullOp (tr r)),
    pull_pair,map_zero]

lemma pull_window (r : Sites .d3 L) (D X : Region .d3 L) (F : ℝ → ℝ) :
    pullOp (tr r) (cfc F (Reading.cellExSpin (torusGraph Dim.d3.toNat L) (move r D) (move r X))) =
      cfc F (Reading.cellExSpin (torusGraph Dim.d3.toNat L) D X) := by
  have hc : Continuous (pullOp (tr r)) :=
    continuous_matrix fun σ ρ => continuous_id.matrix_elem (cfg (tr r) σ) (cfg (tr r) ρ)
  have hM := Reading.cellExSpin_isSelfAdjoint (torusGraph Dim.d3.toNat L) (move r D) (move r X)
  rw [StarAlgHom.map_cfc _ _ _ (Matrix.finite_real_spectrum.continuousOn _) hc hM
    (hM.map (pullOp (tr r))),pull_exchange]

private lemma reindex_product {α M : Type} [DecidableEq α] [Monoid M] (e : α ≃ α)
    {S T : Finset α} (hT : T = S.map e.toEmbedding)
    (F G : α → M) (hF : ∀ x ∈ S, F (e x) = G x)
    (h₁ : (T : Set α).Pairwise (Function.onFun Commute F))
    (h₂ : (S : Set α).Pairwise (Function.onFun Commute G)) :
    T.noncommProd F h₁ = S.noncommProd G h₂ := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    rw [Finset.map_empty] at hT
    subst T
    simp
  | @insert x S hx ih =>
    rw [Finset.map_insert] at hT
    subst T
    have hx' : e.toEmbedding x ∉ S.map e.toEmbedding := by simpa
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hx',
      Finset.noncommProd_insert_of_notMem _ _ _ _ hx]
    exact congrArg₂ (· * ·) (hF x (Finset.mem_insert_self _ _))
      (ih rfl (fun y hy => hF y (Finset.mem_insert_of_mem hy)) _ _)

end Operators

lemma parts_move (l : ℕ) (r v : Sites .d3 L) :
    parts .d3 L l (r+v) = (parts .d3 L l v).map (tr r).finsetCongr.toEmbedding := by
  ext D
  obtain ⟨E,rfl⟩ := (tr r).finsetCongr.surjective D
  exact (mem_parts_move r v E).trans (Finset.mem_map' (tr r).finsetCongr.toEmbedding).symm

/-- Intertwining of the whole product of smooth spectral windows. -/
lemma pull_readSpinOp (r v : Sites .d3 L) (s : Outcome .d3 L l τ v) (X : Region .d3 L) :
    pullOp (tr r) (Reading.readSpinOp .d3 L τ (parts .d3 L l (r+v)) (move r X)
      (moveOutcome l τ r v s)) = Reading.readSpinOp .d3 L τ (parts .d3 L l v) X s := by
  unfold Reading.readSpinOp
  rw [dite_eq_left (parts_disjoint (r+v)),dite_eq_left (parts_disjoint v),Finset.map_noncommProd]
  refine reindex_product (tr r).finsetCongr (parts_move l r v) _ _ ?_ _ _
  intro D hD
  change pullOp (tr r) (cfc (Reading.torusReadTheta τ
    (Reading.extendWindow (moveOutcome l τ r v s) (move r D)))
    (Reading.cellExSpin _ (move r D) (move r X))) = _
  rw [window_move r v s hD,pull_window]

variable (r : Sites .d3 L) (a : Region .d3 L → ℝ) {f g : Wave .d3 L}

omit [Mesh] in
private lemma vec_before (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η))
    (X : Region .d3 L) (σ : Cfg (Sites .d3 L)) :
    holeVec (fun η => (f η : ℂ)) X σ =
      (a X:ℂ) * holeVec (fun η => (g η : ℂ)) (move r X) (cfg (tr r) σ) := by
  have hx : (∀ y ∈ move r X, cfg (tr r) σ y = 0) ↔ (∀ y ∈ X, σ y = 0) := by
    simp only [move,Finset.forall_mem_map,Equiv.toEmbedding_apply,cfg_eq]
  rw [HubbardDoping.holeVec_eq,HubbardDoping.holeVec_eq]
  by_cases hu : ∀ y ∈ X, σ y = 0
  · rw [ite_eq_left hu,ite_eq_left (hx.mpr hu),h,holes_mkConf,push_mk,Complex.ofReal_mul]
    rfl
  · rw [ite_eq_right hu,ite_eq_right (mt hx.mp hu),mul_zero]

lemma vec_move (v : Sites .d3 L) (s : Outcome .d3 L l τ v)
    (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η))
    (X : Region .d3 L) (σ : Cfg (Sites .d3 L)) :
    holeVec (readWave .d3 L l τ v Finset.univ s f) X σ =
      (a X:ℂ) * holeVec (readWave .d3 L l τ (r+v) Finset.univ (moveOutcome l τ r v s) g)
        (move r X) (cfg (tr r) σ) := by
  unfold readWave
  rw [Reading.holeVec_readWave,Reading.holeVec_readWave]
  unfold Reading.readSpinState Matrix.mulVec dotProduct
  conv_rhs => enter [2]; rw [← (cfg (tr r)).sum_comp]
  rw [Finset.mul_sum,← pull_readSpinOp r v s X]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [vec_before r a h,mul_left_comm]
  rfl

lemma read_move (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η))
    (v : Sites .d3 L) (s : Outcome .d3 L l τ v) (η : TJConf (Sites .d3 L)) :
    readWave .d3 L l τ v Finset.univ s f η =
      (a (holes η):ℂ) * readWave .d3 L l τ (r+v) Finset.univ (moveOutcome l τ r v s) g
        (pushConf (tr r) η) := by
  let σ := fun y => (η y).getD 0
  have hs : ∀ y ∈ holes η, σ y = 0 := by
    intro y hy
    have hy' : η y = none := by simpa [holes] using hy
    simp [σ,hy']
  have ht : ∀ y ∈ move r (holes η), cfg (tr r) σ y = 0 := by
    simpa only [move,Finset.forall_mem_map,Equiv.toEmbedding_apply,cfg_eq] using hs
  have he : mkConf (holes η) σ = η := HubbardDoping.mkConf_holes η
  have hv := vec_move r a v s h (holes η) σ
  rw [HubbardDoping.holeVec_eq,HubbardDoping.holeVec_eq,ite_eq_left hs,ite_eq_left ht,
    move,← push_mk,he] at hv
  exact hv

end WeakExchange.Flex
