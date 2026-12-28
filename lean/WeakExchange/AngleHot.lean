-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleRead
public import WeakExchange.FixedWeak
import Mathlib

/-! # The primary snapped hot-cube bound with the angle estimate supplied -/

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

theorem hot_at_side {w C₂ : ℝ}
    (hM : 0 ≤ M) (hτ : 0 < τ) (hς : 0 < ς)
    (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 1 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      let kc := dyadicCutoff ς ζ R
      let Cang := angleMeanConst .d3 (geoConst .d3 M) ς
      ∀ {L q m h : ℕ} [NeZero L] {κ : Type} [Fintype κ]
        {O : Region .d3 L} {z : Sites .d3 L} {ψ : State .d3 L κ}
        {G : PlaneGrid Dim.d3.toNat L} {p : Fin Dim.d3.toNat → Fin q → ℝ}
        (hp : ValidCellParams L m l) (_hgap : G.HasMinGap h) (_hqh : q ≤ 2*h)
        (_hO : G.IsBoxUnion O) (_hne : O.Nonempty)
        (hw₀ : IsBoundedShiftLaw Dim.d3.toNat q M p)
        (_hq : 0 < q) (_hqL : q ∣ L) (_hc : z ∈ corners .d3 L q)
        (_hs : 1 ≤ (q:ℝ)/R) (_hd : 2^kc ∣ L) (hu : nsq ψ = 1),
        let π := draw L m l hw₀
        let s := (q:ℝ)/R
        ∃ hi : ∀ a : Sample .d3 L q m l, (inside O a).Nonempty,
          let Q := sidePrice hp O z ς ζ R τ hu hi
          let D := budget M Cang ς R τ C₂ w q z ψ
          π.mean Q ≤ D ∧ π.mean (fun a => min (Q a) (s^2)) ≤ min D (s^2) ∧
          ∀ B : Sample .d3 L q m l → ℝ, (∀ a, 0 ≤ B a) →
            π.mean (fun a => if s^2 < Q a + B a then s^2 else 0) ≤
              min D (s^2) + π.mean (fun a => min (B a) (s^2)) := by
  have hlo : (2:ℝ)/5 < 9/20 := by norm_num
  have hhi : (9:ℝ)/20 < 1/2 := by norm_num
  have ha := angleMeanConst_nonneg .d3
    (show 0 ≤ geoConst .d3 M by unfold geoConst; positivity) hς
  filter_upwards [primary_hot hlo hhi hτ hς hpath hz hw hzw h₂ ha,
    large_scales τ hlo hhi hς hz hzw,eventually_ge_atTop (0:ℝ)] with R hh hr hr0
  rw [FixedWeak.side_eq_ceil_rpow hr0]
  intro l kc Cang L q m h _ κ _ O z ψ G p hp hgap hqh hO hne hw₀ hq hqL hc hs hd hu π s
  obtain ⟨hR,_,hl,h320,hcut,hlR,_⟩ := hr
  have hR' : 0 < R := by linarith
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hR').mp hs
  have hq' : 320*l ≤ q := by exact_mod_cast h320.trans hRq
  have hζ : ζ ≤ 1 := hzw.le.trans ((one_div_le_one_div_of_le zero_lt_one hw).trans
    (by norm_num))
  have hzq : ζ*R ≤ (q:ℝ) := (mul_le_of_le_one_left hR'.le hζ).trans hRq
  have hqL' := Nat.le_of_dvd (NeZero.pos L) hqL
  have hL : 96 * (Dim.d3.toNat*l) + 8*l + 6 < L := by
    change 96*(3*l) + 8*l + 6 < L
    have := hp.l_pos
    omega
  have hzL : 1/4 * (ζ*R) + 6 < (L:ℝ) := by
    have hq0 : (10:ℝ) ≤ q := by
      have := hp.l_pos
      exact_mod_cast (by omega : 10 ≤ q)
    linarith only [hzq,hq0,Nat.cast_le (α := ℝ) |>.mpr hqL']
  obtain ⟨hk,hk'⟩ := dyadicCutoff_spec hcut
  refine hh hp hgap hqh hO hne hw₀ hq hqL hc hs hd hu ?_
  exact primary_angle hp hq hqL' hgap hqh (by omega) hO hw₀ hς hshell
    (zero_lt_one.trans_le hs) (div_mul_cancel₀ _ hR'.ne').le hz hζ hR (by omega)
    hd hk hk' hlR hL hzL hτ _ _

end WeakExchange.CrudeApply
