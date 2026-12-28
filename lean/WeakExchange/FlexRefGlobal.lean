-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRefScale
public import WeakExchange.GlueAverageDefectGlobal
import Mathlib

/-! # Global bad charge of a near minimizer for the reference count -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Exterior (readings)
open GlueAverage.Defect (count_bounds)

/-- For the prescribed count, a single choice of thresholds controls the raw
bad charge of every near minimizer, uniformly over the mesh. -/
theorem global_charges {α : ℝ} (hα : 1-thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : Flex.FixedAtRatio α) {b w : ℝ} (hb : 0 < b) (hb8 : b < 1/8) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ Cw : ℝ, 0 < Cw →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
      ∀ q : ℕ, S₀ ≤ (q:ℝ)/R → Exterior.Geometry R w q (Exterior.side R) (readings R) →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)] [Mesh], IsEvenTorusSize L →
      ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 →
      ∀ f : Wave .d3 L, sector .d3 L (count .d3 J b L) f → nsq f = 1 →
      let V := vol .d3 R (Finset.univ : Region .d3 L)
      surfaceEnergy .d3 R (R^2*m) Finset.univ f ≤ (-pL .d3 J m L + δ)*V →
      Cw * bad (Exterior.side R) K τ η f Finset.univ ≤ (1/w)*V := by
  obtain ⟨η₀,hη₀,h⟩ := bad_eventually hα hα1 hfixed
  have hw0 : 0 < w := by linarith
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hη'
  obtain ⟨S₀,hS₀,hS⟩ := h hb hb8 hw hη hη'
  refine ⟨S₀,hS₀,?_⟩
  intro Cw hCw
  obtain ⟨δ,τ₀,hδ,hδ',hτ₀,hτ⟩ := hS ((1/w)/Cw) (by positivity)
  refine ⟨δ/2,τ₀,by positivity,by linarith,hτ₀,?_⟩
  intro τ ht ht'
  filter_upwards [hτ τ ht ht',eventually_ge_atTop 1] with R hR hR1
  intro J m hJ hr hm q hq hgeo
  have hr' := zero_lt_one.trans_le hR1
  have hj := (exchange_le hR1 hJ hr).trans
    ((one_div_le_one_div_of_le one_pos hR1).trans_eq one_div_one)
  have hx := cutoff_interior .d3 hJ hj (by positivity : 0 < 8*b) (by linarith)
  filter_upwards [hR hJ hr hm q hq hgeo,
    pressure_limit hJ hr ⟨hx.1.le,hx.2.le⟩ hm (half_pos hδ)] with L hbad hlimit
  intro _ _ _ hev D K hK f hf hn V he
  have hlow := (abs_le.mp (hlimit hev).1).1
  have hp : 0 ≤ R^2 * R^Dim.d3.toNat * pressure (energy .d3 J) (cutoff .d3 J (8*b)) m :=
    mul_nonneg (by positivity) (pressure_nonneg hm)
  have hhi := he.trans (mul_le_mul_of_nonneg_right
    (show -pL .d3 J m L + δ/2 ≤ δ by linarith only [hlow,hp]) (volume_pos .d3 L hr').le)
  obtain ⟨_,h₂⟩ := count_bounds hJ hr hb hb8 hf hn
  have hB := hbad hev D K hK f hn h₂ hhi
  refine (mul_le_mul_of_nonneg_left hB hCw.le).trans_eq ?_
  rw [← mul_assoc,mul_comm Cw,div_mul_cancel₀ _ hCw.ne']

end WeakExchange.Flex
