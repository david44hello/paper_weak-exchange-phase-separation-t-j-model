-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import WeakExchange.FlexRefGlobal
public import WeakExchange.FlexTranslate
public import WeakExchange.FlexBeta
public import WeakExchange.FlexTexture
public import WeakExchange.ReferenceMatch
import Mathlib

/-! # Bad cells of the translated reference in the smooth experiment -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology

open MeasureTheory GlueAverage ReadingMatch SecondCrude SecondCrude.BV
open Exterior (readings)
open scoped Classical
variable {L q m l : ℕ} [NeZero L] {τ R w η b : ℝ}

lemma smooth_anti (hp : WeakExchange.Geometry.ValidCellParams L m l) (hτ : 0 < τ)
    (q : ℕ) (K : Cells .d3 L R w) {e : ℝ} (he : e ≤ η)
    (g : Wave .d3 L) (z : Sites .d3 L) :
    smoothPartBeta hp hτ q K η g z ≤ smoothPartBeta hp hτ q K e g z := by
  unfold smoothPartBeta
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  let M := (partReadCells (d := .d3) hp ω).setup hτ (waveAmp g)
  have hi := integrable_fullWeight_mul_rawBadCharge M K
  refine integral_mono (hi _ _) (hi _ _) fun σ => ?_
  exact mul_le_mul_of_nonneg_left (rawBadCharge_anti_eta K (by linarith) _ _ _)
    (M.fullWeight_nonneg σ)

lemma mean_div {ι : Type} [Fintype ι] (π : Law ι) (F : ι → ℝ) (v : ℝ) :
    π.mean (fun i => F i / v) = π.mean F / v := by
  simp only [Law.mean,Finset.sum_div,mul_div_assoc]

theorem smooth_fraction (hp : WeakExchange.Geometry.ValidCellParams L m l) (hτ : 0 < τ)
    (K : Cells .d3 L R w) (hq : 0 < q) (g : Wave .d3 L) (z : Sites .d3 L) :
    BV.badFraction hp hτ q K η g z =
      (flat (WeakExchange.Geometry.PartSample Dim.d3.toNat L m l)).mean fun ω =>
        letI := jitterMesh hp ω
        Flex.badFraction q l K τ η g z := by
  let u : Sites .d3 L → Kind := fun _ => .unread
  let ν := Outside.unifSiteLaw .d3 L
  let T := WeakExchange.Geometry.PartSample Dim.d3.toNat L m l
  let F := fun t : Sites .d3 L => fun a : T =>
    letI := jitterMesh hp a
    betaMean l q ν K τ η u (shift t g) z
  have he (t : Sites .d3 L) : smoothPartBeta hp hτ q K η (shift t g) z = (flat T).mean (F t) := by
    rw [flat_mean]
    exact jitter_beta hp hτ q K η u (shift t g) z (fun x _ => by
      unfold u; rw [Defect.zone hq]; exact Finset.subset_univ _)
  unfold BV.badFraction BV.fraction
  rw [mean_div,show (fun t => smoothPartBeta hp hτ q K η (shift t g) z) =
    (fun t => (flat T).mean (F t)) from funext he, swap_mean ν (flat T) F,← mean_div]
  exact congrArg (flat T).mean (funext fun a => by
    letI := jitterMesh hp a
    exact (badFraction_eq_betaMean hq l K τ η g z).symm)

set_option maxHeartbeats 1000000 in
theorem reference_bounds
    (hb : 0 < b) (hb8 : b < 1/8) (hw : 8 ≤ w) (he : 0 < η)
    (heb : η ≤ b*rhoStarConst .d3/2) :
    ∃ s₀ : ℝ, 1000*w ≤ s₀ ∧ ∀ S : ℝ, s₀ ≤ S → ∀ Cw : ℝ, 0 < Cw →
    ∀ ε : ℝ, 0 < ε → ∃ (τ : ℝ) (hτ : 0 < τ) (δ : ℝ), τ ≤ ε ∧ 0 < δ ∧
    ∀ᶠ R : ℝ in atTop, ∀ {J μ : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
    Supports (energy .d3 J) (cutoff .d3 J (8*b)) μ →
    ∀ q : ℕ, (q:ℝ)/R ∈ Set.Icc s₀ S → Exterior.Geometry R w q (Exterior.side R) (readings R) →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)], IsEvenTorusSize L →
    ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (m : ℕ) (hp : CellParams L m (Exterior.side R)),
    ∀ g : Wave .d3 L, sector .d3 L (count .d3 J b L) g → nsq g = 1 →
    surfaceEnergy .d3 R (R^2*μ) Finset.univ g ≤
      (-pL .d3 J μ L + δ)*vol .d3 R (Finset.univ : Region .d3 L) →
    ∀ O : Region .d3 L,
    let hv := validCellParams_iff_cellParams.mpr hp
    surfaceMean q O (emptyFraction hv hτ q K η g) ≤ 16*b ∧
    Cw * surfaceMean q O (BV.badFraction hv hτ q K η g) ≤ 1/w := by

  obtain ⟨e₀,he₀,P⟩ := global_charges (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    fixed_at_ratio hb hb8 hw
  let e := min e₀ η
  have hep : 0 < e := lt_min he₀ he
  obtain ⟨s₀,hs,P⟩ := P e hep (min_le_left _ _)
  refine ⟨s₀,hs,?_⟩
  intro S hS Cw hC ε hε
  have hw' : 0 < w := by linarith
  have hρ := Sec1.rhoStarConst_pos .d3
  let v := min (b*rhoStarConst .d3) ((1/w)/Cw)
  have hv : 0 < v := by unfold v; positivity
  let M := (1/w)/v
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨δ,τ₀,hd,_,ht₀,P⟩ := P M hM
  let τ := min τ₀ ε
  have ht : 0 < τ := lt_min ht₀ hε
  refine ⟨τ,ht,δ,min_le_right _ _,hd,?_⟩
  filter_upwards [P τ ht (min_le_left _ _),eventually_gt_atTop (0:ℝ)] with R h hR
  intro J μ hJ hr hsupp q hq hgeo
  filter_upwards [h hJ hr hsupp q hq.1 hgeo, eventually_ge_atTop (3*q), Defect.large_volume hR hb]
    with L hL h3 hlarge
  intro _ _ hev D K hk hK m hp g hg hn hE O hpart
  have hmean : surfaceMean q O (BV.badFraction hpart ht q K η g) ≤ v := by
    refine surfaceMean_le hv.le fun z hz => ?_
    have hz' := (Finset.mem_filter.mp hz).1
    have hstep : BV.badFraction hpart ht q K η g z ≤ BV.badFraction hpart ht q K e g z :=
      (Outside.unifSiteLaw .d3 L).mean_le fun t _ =>
        div_le_div_of_nonneg_right (smooth_anti hpart ht q K (min_le_right _ _) (shift t g) z)
          (by unfold vol; positivity)
    refine hstep.trans ?_
    rw [smooth_fraction hpart ht K D.positive g z]
    let T := WeakExchange.Geometry.PartSample Dim.d3.toNat L m (Exterior.side R)
    rw [← (flat T).mean_const v]
    refine (flat T).mean_le fun a _ => ?_
    letI := jitterMesh hpart a
    have hspec (t : Sites .d3 L) := hL hev D K hK (shift t g) (shift_sector hg t)
      ((shift_nsq t g).trans hn) ((shift_energy hev.1 R (R^2*μ) g t).trans_le hE)
    have hbnd := local_charges D K h3 hk hK hR hM hspec hz'
    exact le_of_mul_le_mul_left (hbnd.trans_eq (div_mul_cancel₀ (1/w) hv.ne').symm) hM
  refine ⟨reference_empty_surface D hpart K hk hK hR hw ht he.le hn heb hb hJ hr hg hlarge
    (hmean.trans (min_le_left _ _)),?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (hmean.trans (min_le_right _ _))

end WeakExchange.Flex
