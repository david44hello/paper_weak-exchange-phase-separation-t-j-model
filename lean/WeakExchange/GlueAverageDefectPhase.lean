-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectRead
import Mathlib

/-! # Translation covariance of the unrestricted phase reading -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

open HubbardCoexistence.Phys.Measurement TorusBox Outside
open HubbardDoping (mkConf holes_mkConf holeVec)
open HubbardDoping.Body (cellIdx fullCell)
open scoped Matrix ComplexConjugate

variable {L l N : ℕ} [NeZero L] [NeZero N]

abbrev tr (r : Sites .d3 L) := Equiv.addLeft r

def move (r : Sites .d3 L) (A : Region .d3 L) := A.map (tr r).toEmbedding

omit [NeZero L] in
@[simp] lemma mem_move (r x : Sites .d3 L) (A : Region .d3 L) :
    r+x ∈ move r A ↔ x ∈ A := Finset.mem_map' (tr r).toEmbedding

omit [NeZero L] in
lemma idx (r v x : Sites .d3 L) (l : ℕ) :
    cellIdx l (r+v) (r+x) = cellIdx l v x := by
  funext j
  simp [HubbardDoping.Body.cellIdx]

lemma move_cell (r v i : Sites .d3 L) (l : ℕ) :
    fullCell l (r+v) i = move r (fullCell l v i) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp [fullCell,idx]

omit [NeZero N] in
lemma move_low (r v : Sites .d3 L) (l : ℕ) (τ : ℝ) (s : Sites .d3 L → ZMod N) :
    lowExchangeRegion .d3 L l N τ (r+v) Finset.univ s =
      move r (lowExchangeRegion .d3 L l N τ v Finset.univ s) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp only [lowExchangeRegion,Finset.mem_biUnion,lowExchangeCells,Finset.mem_filter,
    isReadCell,Finset.subset_univ,move_cell,move,Finset.map_nonempty]
  simp only [Finset.mem_map,Equiv.toEmbedding_apply,tr,Equiv.coe_addLeft,add_right_inj,
    exists_eq_right]

lemma weight_move (r v i x y : Sites .d3 L) (l : ℕ) :
    selCellWt .d3 L l (r+v) Finset.univ i (r+x) (r+y) =
      selCellWt .d3 L l v Finset.univ i x y := by
  simp [selCellWt,isReadCell,cellExWt,move_cell,move,Plaquette.adj_add_iff,idx]

section Transport
variable (r : Sites .d3 L) (a : Region .d3 L → ℝ)

def transport : Amp (Sites .d3 L) →L[ℂ] Amp (Sites .d3 L) :=
  LinearMap.toContinuousLinearMap
    (show Amp (Sites .d3 L) →ₗ[ℂ] Amp (Sites .d3 L) from
      { toFun := fun φ => WithLp.toLp 2 fun η => (a (holes η) : ℂ) * φ (pushConf (tr r) η)
        map_add' := by intro φ ψ; ext η; simp [mul_add]
        map_smul' := by intro c φ; ext η; simp [mul_left_comm] })

lemma transport_apply (φ : Amp (Sites .d3 L)) (η : TJConf (Sites .d3 L)) :
    transport r a φ η = (a (holes η):ℂ) * φ (pushConf (tr r) η) := rfl

lemma transport_sing (x y : Sites .d3 L) (φ : Amp (Sites .d3 L)) (η : TJConf (Sites .d3 L)) :
    (a (holes η):ℂ) * sing (tr r x) (tr r y) φ (pushConf (tr r) η) =
      sing x y (transport r a φ) η := by
  rw [sing_apply,sing_apply,pushConf_apply,pushConf_apply,pushConf_swapAt]
  split_ifs with h
  · rw [transport_apply,transport_apply,Compare.holes_swapAt_occ h.1 h.2]
    ring
  · rw [mul_zero]

lemma transport_op (l : ℕ) (v i : Sites .d3 L) :
    SemiconjBy (transport r a) (selCellOp .d3 L l (r+v) Finset.univ i)
      (selCellOp .d3 L l v Finset.univ i) := by
  unfold SemiconjBy
  ext φ η
  change transport r a (exOp _ φ) η = exOp _ (transport r a φ) η
  rw [transport_apply,exOp_apply,exOp_apply]
  conv_lhs => enter [2]; rw [← Equiv.sum_comp (tr r)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => enter [2]; rw [← Equiv.sum_comp (tr r)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm,transport_sing]
  simp only [tr,Equiv.coe_addLeft,weight_move]

lemma exp_semiconj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Z A B : E →L[ℂ] E} (h : SemiconjBy Z (Complex.I • A) (Complex.I • B)) :
    Z * expI A = expI B * Z := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact h.exp_right.eq

lemma transport_meas (l : ℕ) (v : Sites .d3 L) (s : Sites .d3 L → ZMod N)
    (φ : Amp (Sites .d3 L)) :
    transport r a (meas (selCellOp .d3 L l (r+v) Finset.univ) s φ) =
      meas (selCellOp .d3 L l v Finset.univ) s (transport r a φ) := by
  unfold meas
  rw [map_four]
  congr 1
  funext b
  rw [map_smul]
  have he : SemiconjBy (transport r a) (Complex.I • gen (selCellOp .d3 L l (r+v) Finset.univ) b)
      (Complex.I • gen (selCellOp .d3 L l v Finset.univ) b) := by
    unfold SemiconjBy gen
    rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      generalize (b i).val = n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,succ_nsmul,mul_add,add_mul,ih,(transport_op r a l v i).eq]
  exact congrArg (fun X : Amp (Sites .d3 L) →L[ℂ] Amp (Sites .d3 L) => (wt b:ℂ) • X φ)
    (exp_semiconj he)

lemma read_move {f g : Wave .d3 L}
    (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η)) (v : Sites .d3 L)
    (s : Sites .d3 L → ZMod N) (η : TJConf (Sites .d3 L)) :
    readWave .d3 L l N v Finset.univ s f η =
      (a (holes η):ℂ) * readWave .d3 L l N (r+v) Finset.univ s g (pushConf (tr r) η) := by
  have hf : cplx f = transport r a (cplx g) := by
    ext ξ
    rw [cplx_apply,transport_apply,cplx_apply,h,Complex.ofReal_mul]
  unfold readWave readAmp
  rw [hf,← transport_meas,transport_apply]

end Transport
end WeakExchange.GlueAverage.Defect
