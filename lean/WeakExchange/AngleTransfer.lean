-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleMeanSurfaceProb
public import WeakExchange.CrudeApplyReturn
public import WeakExchange.WhitneyTexture
import Mathlib

/-! # The same angles on the exterior read space -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading WeakExchange.Geometry Filter Topology
open WeakExchange.AngleMean
open scoped ComplexConjugate

variable {d : Dim} {L kc l q m h : ℕ} [NeZero L] {ς ζ R τ M s : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] in
lemma field_eq_ext (c : Sites d L → ι) (A : Finset ι) (Y : Region d L)
    (g : Sector d L) (ω : Labels d L A) :
    field c A Y g ω = extTexAmp c A Y g ω := by
  funext x
  ext j σ
  exact (extTexAmp_apply c A Y g ω x j σ).symm

omit [Fintype ι] in
lemma singleAngle_eq (I : Region d L) (c : Sites d L → ι) (A : Finset ι)
    (Y : Region d L) (ς ζ R : ℝ) (kc : ℕ) (ψ : State d L κ) :
    singleAngle I c A Y ς ζ R kc ψ =
      ∑ e ∈ bonds d L (crudeLayer d I (thicken d 1 Y) (4 * ζ * R + 1)),
        extAngleEnsemble (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ κ)).toLinearIsometry
          Iᶜ ς kc c A ψ e.1 e.2 := by
  unfold singleAngle total extAngleEnsemble extAnglePrice
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun X _ => ?_
  simp only [angle,field_eq_ext,kernel,whitney_application]
  rfl

theorem angle_event (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : PlaneGrid d.toNat L} (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q)
    {O : Region d L} (hO : G.IsBoxUnion O) {p : Fin d.toNat → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d.toNat q M p)
    (hs : 0 < s) (hR : 0 < R) (hlo : s*R ≤ (q:ℝ)) :
    AngleSurfaceCellLaw d (draw L m l hw) (inside O)
      (fun a x y => boxAt hp a.2 x ≠ boxAt hp a.2 y)
      (1024 * (d.toNat:ℝ) * M / 11) s R l := by
  have he (u : PartSample d.toNat L m l) (x y : Sites d L) :
      boxAt hp u x = boxAt hp u y ↔ partCellMap d hp u x = partCellMap d hp u y := by
    have hy := (boxAt_eq hp u y _).mpr (mem_cell_partCellMap hp u y)
    rw [hy,boxAt_eq,partCellMap_eq_iff]
  have ha := snappedSurface_angleSurfaceCellLaw hp hq hqL hgap hqh hlq hO hw hs hR hlo
  have hb : (fun (a : Sample d L q m l) x y => boxAt hp a.2 x ≠ boxAt hp a.2 y) =
      (fun a x y => partCellMap d hp a.2 x ≠ partCellMap d hp a.2 y) := by
    funext a x y
    exact propext (not_congr (he _ x y))
  convert ha using 1
  · rfl
  · rfl

end WeakExchange.CrudeApply
