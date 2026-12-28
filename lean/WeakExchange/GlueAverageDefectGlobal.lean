-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectScale
import Mathlib

/-! # The two raw charges for every near minimizer of the reference count -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open Exterior (readings)

lemma large_volume (hR : 0 < R) (hb : 0 < b) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      1 ≤ b * rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) := by
  have hρ := Sec1.rhoStarConst_pos .d3
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (R^3/(b*rhoStarConst .d3))] with L hL
  intro _
  rw [vol_univ,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have hL' := (div_le_iff₀ (by positivity : 0 < b*rhoStarConst .d3)).mp hL
  rw [mul_comm]
  exact hL'.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_self_pow (by decide : Dim.d3.toNat ≠ 0) L)) (by positivity))

lemma count_bounds (hJ : 0 < J) (hr : R = polaronR .d3 (4/J)) (hb : 0 < b) (hb' : b < 1/8)
    (hf : sector .d3 L (count .d3 J b L) f) (hn : nsq f = 1) :
    let V := vol .d3 R (Finset.univ : Region .d3 L)
    (1-8*b)*rhoStarConst .d3*V - 1 < occupation .d3 Finset.univ f ∧
      occupation .d3 Finset.univ f ≤ rhoStarConst .d3*V := by
  intro V
  have hR : 0 < R := hr.symm ▸ polaronR_pos .d3 (by positivity)
  have hv : 0 < V := volume_pos .d3 L hR
  have hρ := Sec1.rhoStarConst_pos .d3
  rw [occupation_univ hf,hn,mul_one,count_eq hJ hr]
  constructor
  · rw [sub_lt_iff_lt_add]
    exact Nat.lt_floor_add_one _
  · exact (Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) hρ.le) hv.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ.le (by linarith)) hv.le)

/-- The phase threshold can be decreased after specifying the desired
coefficient on the bad cells. All translates of a near minimizer qualify. -/
theorem global_charges {α : ℝ} (hα : 1-thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : Exterior.FixedAtRatio α) {b w : ℝ} (hb : 0 < b) (hb8 : b < 1/8) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ Cw : ℝ, 0 < Cw →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
      ∀ q : ℕ, S₀ ≤ (q:ℝ)/R → Exterior.Geometry R w q (Exterior.side R) (readings R) →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
      ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 →
      ∀ f : Wave .d3 L, sector .d3 L (count .d3 J b L) f → nsq f = 1 →
      let V := vol .d3 R (Finset.univ : Region .d3 L)
      surfaceEnergy .d3 R (R^2*m) Finset.univ f ≤ (-pL .d3 J m L + δ)*V →
      Cw * bad (Exterior.side R) (readings R) K τ η f Finset.univ ≤ (1/w)*V ∧
      emptyVol (Exterior.side R) (readings R) K τ η f Finset.univ ≤ 12*b*V := by
  obtain ⟨η₀,hη₀,h⟩ := bad_eventually hα hα1 hfixed
  have hρ := Sec1.rhoStarConst_pos .d3
  have hw0 : 0 < w := by linarith
  refine ⟨min η₀ (b*rhoStarConst .d3),by positivity,?_⟩
  intro η hη hη'
  obtain ⟨S₀,hS₀,hS⟩ := h hb hb8 hw hη (le_min_iff.mp hη').1
  refine ⟨S₀,hS₀,?_⟩
  intro Cw hCw
  let ε := min (b*rhoStarConst .d3) ((1/w)/Cw)
  obtain ⟨δ,τ₀,hδ,hδ',hτ₀,hτ⟩ := hS ε (by unfold ε; positivity)
  refine ⟨δ/2,τ₀,by positivity,by linarith,hτ₀,?_⟩
  intro τ ht ht'
  filter_upwards [hτ τ ht ht',eventually_ge_atTop 1] with R hR hR1
  intro J m hJ hr hm q hq hgeo
  have hr' := zero_lt_one.trans_le hR1
  have hj := (exchange_le hR1 hJ hr).trans
    ((one_div_le_one_div_of_le one_pos hR1).trans_eq one_div_one)
  have hx := cutoff_interior .d3 hJ hj (by positivity : 0 < 8*b) (by linarith)
  filter_upwards [hR hJ hr hm q hq hgeo,large_volume hr' hb,
    pressure_limit hJ hr ⟨hx.1.le,hx.2.le⟩ hm (half_pos hδ)] with L hbad hV hlimit
  intro _ _ hev D K hK f hf hn V he
  have hlow := (abs_le.mp (hlimit hev).1).1
  have hp : 0 ≤ R^2 * R^Dim.d3.toNat * pressure (energy .d3 J) (cutoff .d3 J (8*b)) m :=
    mul_nonneg (by positivity) (pressure_nonneg hm)
  have hhi := he.trans (mul_le_mul_of_nonneg_right
    (show -pL .d3 J m L + δ/2 ≤ δ by linarith only [hlow,hp]) (volume_pos .d3 L hr').le)
  obtain ⟨h₁,h₂⟩ := count_bounds hJ hr hb hb8 hf hn
  have hB := hbad hev D K hK f hn h₂ hhi
  have hmB := (mul_le_mul_of_nonneg_right (min_le_left (b*rhoStarConst .d3) ((1/w)/Cw))
    (volume_pos .d3 L hr').le)
  refine ⟨?_,empty_fraction hgeo.read hn hr' hw hη (le_min_iff.mp hη').2 h₁ hV (hB.trans hmB)⟩
  have hBC := (le_div_iff₀ hCw).mp (show ε ≤ (1/w)/Cw from min_le_right _ _)
  refine (mul_le_mul_of_nonneg_left hB hCw.le).trans ?_
  rw [← mul_assoc,mul_comm Cw]
  exact mul_le_mul_of_nonneg_right hBC (volume_pos .d3 L hr').le

end WeakExchange.GlueAverage.Defect
