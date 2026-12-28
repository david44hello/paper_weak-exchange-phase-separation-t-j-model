-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectCells
import Mathlib

/-! # The actual phase reading, its trace loss, and the occupation identity -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open Outside

def rawMass (l N : ℕ) [NeZero N] (f : Wave .d3 L) : Observable .d3 L N :=
  fun v s ω => (rawPair .d3 L l v (readWave .d3 L l N v Finset.univ s f) ω).localTrace Finset.univ

def bad (l N : ℕ) [NeZero N] (K : Cells .d3 L R w) (τ η : ℝ) (f : Wave .d3 L)
    (Y : Region .d3 L) := mean l N f (betaObs l N K τ η Finset.univ f Y)

def emptyVol (l N : ℕ) [NeZero N] (K : Cells .d3 L R w) (τ η : ℝ) (f : Wave .d3 L)
    (Y : Region .d3 L) := mean l N f (vEmptyObs l N K τ η Finset.univ f Y)

def lost (l N : ℕ) [NeZero N] (τ : ℝ) (f : Wave .d3 L) :=
  mean l N f (traceLoss .d3 L l N τ Finset.univ f Finset.univ)

/-- One finite sample computes the continuous readings exactly for every
region, together with a specified further energy observation. -/
theorem sample (hN : 2 ≤ N) (hn : nsq f = 1) (K : Cells .d3 L R w)
    (hR : 0 < R) (τ η : ℝ) (U : Observable .d3 L N) (hu : SummableLabel l Finset.univ f U) :
    ∃ X : Sample l N Finset.univ f,
      X.avg U = mean l N f U ∧ X.avg (rawMass l N f) = occupation .d3 Finset.univ f ∧
      X.avg (traceLoss .d3 L l N τ Finset.univ f Finset.univ) = lost l N τ f ∧
      (∀ Y, X.avg (betaObs l N K τ η Finset.univ f Y) = bad l N K τ η f Y) ∧
      (∀ Y, X.avg (vEmptyObs l N K τ η Finset.univ f Y) = emptyVol l N K τ η f Y) := by
  let F : Fin 5 × Region .d3 L → Observable .d3 L N := fun z =>
    ![U,rawMass l N f,traceLoss .d3 L l N τ Finset.univ f Finset.univ,
      betaObs l N K τ η Finset.univ f z.2,vEmptyObs l N K τ η Finset.univ f z.2] z.1
  have hi (z) : SummableLabel l Finset.univ f (F z) := by
    rintro v s
    rcases z with ⟨j,Y⟩
    let φ := readWave .d3 L l N v Finset.univ s f
    let Ω := lowExchangeRegion .d3 L l N τ v Finset.univ s
    fin_cases j
    · exact hu v s
    · exact integrable_raw_localTrace (l := l) v φ Finset.univ
    · exact integrable_raw_localTrace (l := l) v φ (Finset.univ \ Ω)
    · exact integrable_spinLabelWeight_untruncBadCharge (l := l) K (2*η) v Ω Y φ
    · exact integrable_spinLabelWeight_untruncEmptyVolume (l := l) hR K (2*η) v Ω Y φ
  obtain ⟨n,ν,v,s,ω,hp,he⟩ := finite_label_law (l := l) hN (unifSiteLaw .d3 L)
    Finset.univ hn F hi
  exact ⟨⟨n,ν,v,s,ω,hp⟩,he (0,∅),(he (1,∅)).trans
    (labelMean_rawPair_localTrace (l := l) hN _ _ _ f),he (2,∅),fun Y => he (3,Y),fun Y => he (4,Y)⟩

theorem empty_le (hN : 2 ≤ N) (hn : nsq f = 1) (K : Cells .d3 L R w)
    (hR : 0 < R) (hw : 8 ≤ w) (hη : 0 < η) (τ : ℝ) (l : ℕ) :
    occupation .d3 Finset.univ f + rhoStarConst .d3 * emptyVol l N K τ η f Finset.univ ≤
      (rhoStarConst .d3 + 2*η) * vol .d3 R (Finset.univ : Region .d3 L) +
        bad l N K τ η f Finset.univ := by
  obtain ⟨X,_,hx,_,hb,he⟩ := sample hN hn K hR τ η (rawMass l N f)
    (fun v s => integrable_raw_localTrace (l := l) v _ _)
  rw [← hx,← he,← hb]
  unfold Sample.avg
  rw [← Law.mean_scale,← Law.mean_add]
  refine le_trans ?_ (le_of_eq (congrArg (· + _) (X.ν.mean_const _)))
  rw [← Law.mean_add]
  exact X.ν.mean_le fun i _ => empty_account K hR hw (by positivity : 0 ≤ 2*η)
    (X.raw i) rfl (lowExchangeRegion .d3 L l N τ (X.v i) Finset.univ (X.s i))

/-- There are no unread sites on the full zone. In particular the trace
loss depends on total kinetic energy and total occupation alone. -/
theorem loss_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l N : ℕ} [NeZero L] [NeZero N] {R τ : ℝ},
      2 ≤ N → 1 ≤ l → 20*(2*l+2) ≤ L → 0 < τ → 0 < R → ∀ f : Wave .d3 L,
      lost l N τ f ≤ C/τ * ((l:ℝ)/R)^2 * (R^2 * kinetic .d3 Finset.univ f) +
        13/(τ*(N:ℝ)) * occupation .d3 Finset.univ f := by
  obtain ⟨C,hC,h⟩ := local_outside_lowExchange_le .d3
  refine ⟨C,hC,?_⟩
  intro L l N _ _ R τ hN hl hL ht hr f
  let π := unifSiteLaw .d3 L
  let r : ℝ := loopLen Dim.d3.toNat (2*l)
  unfold lost mean labelMean
  refine le_trans (π.mean_le (g := fun _ => C/τ * ((l:ℝ)/R)^2 *
    (R^2 * kinetic .d3 Finset.univ f) + 13/(τ*(N:ℝ)) * occupation .d3 Finset.univ f) ?_)
    (π.mean_const _).le
  intro v _
  refine (h L l N hN hl hL ht hr (le_refl r) v Finset.univ Finset.univ
    (fun x _ => ⟨⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,Finset.subset_univ _⟩) f).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Crude.kinetic_mono (Finset.subset_univ _) f) (sq_nonneg R)) (by positivity)) _

end WeakExchange.GlueAverage.Defect
