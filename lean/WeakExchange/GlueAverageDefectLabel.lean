-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectPhase
public import WeakExchange.GlueAverageDefectSpin
import Mathlib

/-! # Transporting the coherent labels with their product measure -/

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

open MeasureTheory HubbardDoping.Spin
open HubbardDoping.Body (ampl allMeasure cellSites)

section Labels
variable {V : Type} [Fintype V] [DecidableEq V] (e : V ≃ V)

def setsEquiv : Finset V ≃ᵐ Finset V where
  toEquiv := e.finsetCongr
  measurable_toFun := fun _ _ => trivial
  measurable_invFun := fun _ _ => trivial

omit [Fintype V] [DecidableEq V] in
lemma keepCount : MeasurePreserving (setsEquiv e) Measure.count Measure.count := by
  refine ⟨(setsEquiv e).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (setsEquiv e).measurable hs, Measure.count_apply
    (hs.preimage (setsEquiv e).measurable), Measure.count_apply hs,
    ← (setsEquiv e).injective.encard_image, Set.image_preimage_eq _ (setsEquiv e).surjective]

def labelEquiv : Label V ≃ᵐ Label V :=
  (MeasurableEquiv.refl _).prodCongr (setsEquiv e)

lemma keepLabel : MeasurePreserving (labelEquiv e) (labelMeasure V) (labelMeasure V) :=
  (MeasurePreserving.id dirMeasure).prod (keepCount e)

def labelsEquiv : (V → Label V) ≃ᵐ (V → Label V) :=
  MeasurableEquiv.arrowCongr' (Equiv.refl _) (labelEquiv e)

lemma keepLabels : MeasurePreserving (labelsEquiv e) (allMeasure V V) (allMeasure V V) := by
  let _ : SigmaFinite (labelMeasure V) := by unfold labelMeasure; infer_instance
  exact measurePreserving_arrowCongr' (fun _ : V => labelMeasure V) (fun _ => labelMeasure V)
    (Equiv.refl _) (labelEquiv e) (fun _ => keepLabel e)

omit [Fintype V] [DecidableEq V] in
lemma labels_apply (ω : V → Label V) (i : V) : labelsEquiv e ω i = pushLabel e (ω i) := rfl

omit [Fintype V] in
lemma push_mk (X : Finset V) (σ : Cfg V) :
    pushConf e (mkConf X σ) = mkConf (X.map e.toEmbedding) (cfg e σ) := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [pushConf_apply]
  simp [mkConf]

end Labels

variable (r : Sites .d3 L) (a : Region .d3 L → ℝ) {f g : Wave .d3 L}
    (v : Sites .d3 L) (s : Sites .d3 L → ZMod N) (ω : Sites .d3 L → Label (Sites .d3 L))

lemma sites_move (l : ℕ) (X : Region .d3 L) (i : Sites .d3 L) :
    cellSites (cellIdx l (r+v)) (move r X) i = move r (cellSites (cellIdx l v) X i) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp [HubbardDoping.Body.cellSites,idx]

lemma vec_move (l : ℕ) (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η))
    (X : Region .d3 L) (σ : Cfg (Sites .d3 L)) :
    holeVec (readWave .d3 L l N v Finset.univ s f) X σ =
      (a X:ℂ) * holeVec (readWave .d3 L l N (r+v) Finset.univ s g) (move r X) (cfg (tr r) σ) := by
  have hx : (∀ y ∈ move r X, cfg (tr r) σ y = 0) ↔ (∀ y ∈ X, σ y = 0) := by
    simp only [move,Finset.forall_mem_map,Equiv.toEmbedding_apply,cfg_eq]
  rw [HubbardDoping.holeVec_eq,HubbardDoping.holeVec_eq]
  by_cases hu : ∀ y ∈ X, σ y = 0
  · rw [ite_eq_left hu,ite_eq_left (hx.mpr hu),read_move r a h,holes_mkConf,push_mk]
    rfl
  · rw [ite_eq_right hu,ite_eq_right (mt hx.mp hu),mul_zero]

lemma label_move (l : ℕ) (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η)) (X : Region .d3 L) :
    labelAmp .d3 L l v (readWave .d3 L l N v Finset.univ s f) ω X =
      (a X:ℂ) * labelAmp .d3 L l (r+v) (readWave .d3 L l N (r+v) Finset.univ s g)
        (labelsEquiv (tr r) ω) (move r X) := by
  unfold labelAmp ampl
  conv_rhs => enter [2]; rw [← (cfg (tr r)).sum_comp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [vec_move r a v s l h,mul_left_comm]
  simp only [sites_move,labels_apply]
  simp only [move,vec_cov]

lemma weight_cov (l : ℕ) (h : ∀ η, f η = a (holes η) * g (pushConf (tr r) η))
    (ha : ∀ X, (a X)^2 = 1) :
    spinLabelWeight .d3 L l v (readWave .d3 L l N v Finset.univ s f) ω =
      spinLabelWeight .d3 L l (r+v) (readWave .d3 L l N (r+v) Finset.univ s g)
        (labelsEquiv (tr r) ω) := by
  unfold spinLabelWeight
  conv_rhs => rw [← Equiv.sum_comp (tr r).finsetCongr]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [label_move r a v s ω l h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,ha,one_mul]
  rfl

end WeakExchange.GlueAverage.Defect
