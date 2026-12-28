-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectMean
public import WeakExchange.GlueAverageDefectTexture
import Mathlib

/-! # The translated reference defects in the proof of Proposition 5.1 -/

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

lemma fraction_nonneg (hR : 0 < R) (K : Cells .d3 L R w) (q l N : ℕ) [NeZero N]
    (τ η : ℝ) (f : Wave .d3 L) (z : Sites .d3 L) :
    0 ≤ badFraction q l N K τ η f z ∧ 0 ≤ emptyFraction q l N K τ η f z := by
  have hv : 0 ≤ vol .d3 R (enlarged .d3 L q z) := by unfold vol; positivity
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg
      ((Outside.unifSiteLaw .d3 L).nonnegative t) ?_) hv
    unfold bad mean Outside.labelMean
    refine Finset.sum_nonneg fun v _ => mul_nonneg ((Outside.unifSiteLaw .d3 L).nonnegative v)
      (Finset.sum_nonneg fun s _ => MeasureTheory.integral_nonneg fun ω =>
        mul_nonneg (Outside.spinLabelWeight_nonneg ..) ?_)
    unfold Outside.betaObs Outside.untruncBadCharge
    refine Finset.sum_nonneg fun i _ => ?_
    split <;> [exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..);exact le_rfl]
  · refine div_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg
      ((Outside.unifSiteLaw .d3 L).nonnegative t) ?_) hv
    unfold emptyVol mean Outside.labelMean
    refine Finset.sum_nonneg fun v _ => mul_nonneg ((Outside.unifSiteLaw .d3 L).nonnegative v)
      (Finset.sum_nonneg fun s _ => MeasureTheory.integral_nonneg fun ω =>
        mul_nonneg (Outside.spinLabelWeight_nonneg ..) ?_)
    unfold Outside.vEmptyObs Outside.untruncEmptyVolume
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · unfold vol; positivity
    · exact le_rfl

/-- At every fixed enlarged cube, average the actual full-zone phase
reading of the gauge-translated reference over all translations. The
estimate is uniform in the corner, aligned cell grid and near minimizer.
Here `Texture.fixed_at_ratio` supplies the pre-reading estimate. -/
theorem reference_fractions (hb : 0 < b) (hb8 : b < 1/8) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ Cw : ℝ, 0 < Cw →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
      ∀ q : ℕ, S₀ ≤ (q:ℝ)/R → Exterior.Geometry R w q (Exterior.side R) (readings R) →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
      ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
      ∀ g : Wave .d3 L, sector .d3 L (count .d3 J b L) g → nsq g = 1 →
      surfaceEnergy .d3 R (R^2*m) Finset.univ g ≤
        (-pL .d3 J m L + δ)*vol .d3 R (Finset.univ : Region .d3 L) →
      ∀ z ∈ corners .d3 L q,
        emptyFraction q (Exterior.side R) (readings R) K τ η g z ≤ 12*b ∧
        Cw * badFraction q (Exterior.side R) (readings R) K τ η g z ≤ 1/w := by
  obtain ⟨α,hα,hα',hfixed⟩ := fixed_input
  obtain ⟨η₀,hη₀,h⟩ := global_charges hα hα' hfixed hb hb8 hw
  refine ⟨η₀,hη₀,?_⟩
  intro η he he'
  obtain ⟨S,hS,hs⟩ := h η he he'
  refine ⟨S,hS,?_⟩
  intro Cw hc
  obtain ⟨δ,τ₀,hδ,hδ',ht₀,hτ⟩ := hs Cw hc
  refine ⟨δ,τ₀,hδ,hδ',ht₀,?_⟩
  intro τ ht ht'
  filter_upwards [hτ τ ht ht'] with R hR
  intro J m hJ hr hm q hq hgeo
  have hr' : 0 < R := hr.symm ▸ polaronR_pos .d3 (by positivity)
  filter_upwards [hR hJ hr hm q hq hgeo,eventually_ge_atTop (3*q)] with L hL h3
  intro _ _ hev D K hk hK g hg hn hcost z hz
  have hspec (t : Sites .d3 L) := hL hev D K hK (shift t g) (shift_sector hg t)
    ((shift_nsq t g).trans hn) ((shift_energy hev.1 R (R^2*m) g t).trans_le hcost)
  exact (local_charges (l := Exterior.side R) (τ := τ) (η := η) (b := b)
    D K h3 hk hK hr' hgeo.read hn hc hspec hz).symm

/-- The two requested bounds for a common reference state of the
rounded count, chosen before all grid and observation choices at size L. -/
theorem exists_reference (hb : 0 < b) (hb8 : b < 1/8) (hw : 8 ≤ w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ Cw : ℝ, 0 < Cw →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ {J m : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      Supports (energy .d3 J) (cutoff .d3 J (8*b)) m →
      ∀ q : ℕ, S₀ ≤ (q:ℝ)/R → Exterior.Geometry R w q (Exterior.side R) (readings R) →
      ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
      ∃ g : Wave .d3 L, sector .d3 L (count .d3 J b L) g ∧ nsq g = 1 ∧
        surfaceEnergy .d3 R (R^2*m) Finset.univ g ≤
          (-pL .d3 J m L + ξ/2)*vol .d3 R (Finset.univ : Region .d3 L) ∧
        ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
        ∀ z ∈ corners .d3 L q,
          emptyFraction q (Exterior.side R) (readings R) K τ η g z ≤ 16*b ∧
          Cw * badFraction q (Exterior.side R) (readings R) K τ η g z ≤ 1/w := by
  obtain ⟨η₀,hη₀,h⟩ := reference_fractions hb hb8 hw
  refine ⟨η₀,hη₀,?_⟩
  intro η he he'
  obtain ⟨S,hS,hs⟩ := h η he he'
  refine ⟨S,hS,?_⟩
  intro Cw hc
  obtain ⟨δ,τ₀,hδ,_,ht₀,hτ⟩ := hs Cw hc
  refine ⟨τ₀,ht₀,?_⟩
  intro τ ht ht'
  filter_upwards [hτ τ ht ht',scales .d3 hb hb8 (by linarith : 4 ≤ w)] with R hR hsc
  intro J m hJ hr hm q hq hgeo ξ hξ
  obtain ⟨hx,_,hμ,hp,_⟩ := hsc.2.2 hJ hr hm
  filter_upwards [hR hJ hr hm q hq hgeo,
    prepare hJ hr hb hb8 (by linarith : 0 < w) hx hm hμ hp hξ hδ] with L hL hprep
  intro _ _ hev
  obtain ⟨_,_,_,g,hg,hn,hξ',hδ',_⟩ := hprep hev
  refine ⟨g,hg,hn,hξ',?_⟩
  intro D K hk hK z hz
  obtain ⟨hE,hB⟩ := hL hev D K hk hK g hg hn hδ' z hz
  exact ⟨hE.trans (by linarith),hB⟩

end WeakExchange.GlueAverage.Defect
