-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotBill
public import WeakExchange.JointHotCutBridge
public import WeakExchange.ForcedFullAll
import Mathlib

/-! # The modified trial at a single direction -/

@[expose] public section
noncomputable section
namespace WeakExchange.SmoothCollar
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb ReadingMatch Filter

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}


open GlueAverage FullCharge GluePrice JointState HotCubes CrudeApply.Strip MeasureTheory
open scoped Classical
variable {g f₀ : Wave .d3 L} {O S : Region .d3 L} {θ ς ζ μ a c B : ℝ} {h k kc : ℕ}

open WeakExchange.Geometry
open HubbardTexture (sq2)
variable {I J : Region .d3 L} {P P' : Finset (Region .d3 L)}
  {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [Fintype κ']

def retainedCost (s : Side I τ P ι κ) (K : Cells .d3 L R w)
    (l q kc : ℕ) (ς ζ θ μ : ℝ) (H : Region .d3 L) (i : SpinGrid.Index w) :=
  ∫ ω, ForcedFull.allCost s K l q kc ς ζ θ μ H i ω ∂readMeasure I τ P ι

set_option maxHeartbeats 1500000 in
theorem modified_energy :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ slopeCap →
    ∀ {q m l : ℕ}, 14*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → 2*q < L → ValidCellParams L m l →
    ∀ (S : Region .d3 L), S ⊆ corners .d3 L q →
    ∀ (v : Sites .d3 L), (∀ i, (v i).val < q) →
    ∀ (a : PartSample Dim.d3.toNat L m l),
    let O := S.biUnion (cube q)
    let I := snappedSurface m l O v a
    ∀ {J : Region .d3 L} {τ w ς ζ θ : ℝ} {kc : ℕ} {P P' : Finset (Region .d3 L)}
      {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      [Fintype κ] [Fintype κ'] (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
      (_A : SpinScales .d3 L R w ς ζ θ kc) (K : Cells .d3 L R w) (i : SpinGrid.Index w),
      Separated R w I J → 0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      10*w*R + 6*l ≤ (q:ℝ) → ζ ≤ 1/100 → 4*ζ+1/R ≤ 1 → 0 ≤ μ →
      R ≤ L → 64 ≤ w*R → w*R ≤ 32*L → Boxes l P → Boxes l P' →
      let Q := qCube s R ζ ς kc q
      let B := badCharge s K θ q
      let H := HotCubes.hotCubes .d3 q R O Q B
      Integrable (ForcedFull.allCost s K l q kc ς ζ θ μ H i) (readMeasure I τ P ι) →
      ∃ Ξ : Trial .d3 L, nsq Ξ = 1 ∧
        surfaceEnergy .d3 R μ Finset.univ Ξ ≤
          surfaceEnergy .d3 R μ I s.wave + surfaceEnergy .d3 R μ J r.wave +
          stripBill R q O Q B + (retainedCost s K l q kc ς ζ θ μ H i +
            sideIntegral r K I J ς μ θ kc l i) +
          bulkError R μ I J + JointHotCut.wallCost R I J := by
  obtain ⟨R₀,hr₀,hcut⟩ := JointHotCut.lemma_14_2_interior_boundary .d3 slopeCap
  refine ⟨R₀,hr₀,?_⟩
  intro L _ R μ hR hcap q m l hq hl hd hL hp S hS v hv a U W
    Y τ w ς ζ θ kc P P' ι ι' κ κ' _ _ _ _ _ _ s r A K i sep hτ h₁ h₂ hcol hz hzR hμ
    hRL hwR hwL hb hb' Q B H hint
  have hu := SpinGrid.spin_unit w i
  have gap₀ := SpinScales.gap_of_separated s r sep
  let C := A.collar K K s r hu gap₀
  obtain ⟨old,new,_,_,_,hm,_,_,_,_,_,_,_,hi⟩ :=
    hcut hR hcap hq hl hd hL hp S hS v hv a s r A K K hu gap₀ 0 hτ h₁ h₂ hcol hz
  have hl1 := hp.l_pos
  obtain ⟨hF,_,hpoint,ht⟩ := JointHotCut.marginal_hotPrice A K K s r hu gap₀ hl1 (by omega)
    hb hb' q H 0 hτ h₂ hzR hμ hRL hwR hwL sep hm
  have hf : (∫ ω, JointHotCut.leftCost (JointHotCut.forced C K q H) (hotBoundary .d3 R q W H)
      ζ μ (freeRate .d3 l) ω ∂readMeasure W τ P ι) ≤ retainedCost s K l q kc ς ζ θ μ H i :=
    integral_mono hF hint hpoint
  have hleft : JointHotCut.interiorBoundary R μ ζ W new ≤
      surfaceEnergy .d3 R μ W s.wave + stripBill R q U Q B := by
    rw [stripBill,← add_assoc]
    exact hi
  refine ⟨new,hm.unit,ht.trans ?_⟩
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine (add_le_add (add_le_add (add_le_add hleft le_rfl) hf) le_rfl).trans_eq ?_
  change surfaceEnergy .d3 R μ W s.wave + stripBill R q U Q B +
    surfaceEnergy .d3 R μ Y r.wave + retainedCost s K l q kc ς ζ θ μ H i +
    sideIntegral r K W Y ς μ θ kc l i = _
  abel

end WeakExchange.SmoothCollar
