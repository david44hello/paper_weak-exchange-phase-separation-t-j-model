-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRefBad
public import WeakExchange.FlexMeanLaw
public import WeakExchange.FlexMoments
public import WeakExchange.GlueAverageDefectBudget
import Mathlib

/-! # The raw reference charge and the truncated energy -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Outside (unifSiteLaw)
open GlueAverage.Defect (scale_one cut_budget)

variable [Mesh] {L q l : ℕ} [NeZero L] {R w μ b τ η δ ξ : ℝ} {f : Wave .d3 L}

/-- Full-torus truncated cost in the reduction with empty interior. -/
def refEnergyObs (l : ℕ) (W : Window) (R μ δ τ : ℝ) (f : Wave .d3 L) :
    Observable .d3 L l τ := fun v s ω =>
  let p := truncPair .d3 L l v (lowExchangeRegion .d3 L l τ v Finset.univ s)
    (readWave .d3 L l τ v Finset.univ s f) ω
  (1-δ) * p.excess W R μ Finset.univ + (δ/4) * p.q W R Finset.univ

lemma refEnergy_integrable (l : ℕ) (W : Window) (R μ δ τ : ℝ) (f : Wave .d3 L) :
    SummableLabel l τ Finset.univ f (refEnergyObs l W R μ δ τ f) := by
  intro v s
  have ht := integrable_spinLabelWeight_scalePair_truncPair (l := l) v
    (lowExchangeRegion .d3 L l τ v Finset.univ s)
    (readWave .d3 L l τ v Finset.univ s f) (fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) W R μ Finset.univ
  refine ((ht.2.2.2.const_mul (1-δ)).add (ht.2.1.const_mul (δ/4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply,refEnergyObs]
  rw [scale_one _ (fun _ => ⟨zero_le_one,le_rfl⟩)]
  ring

/-- Trace lost upon restricting the pair to its low cells. -/
def refLoss (l : ℕ) (τ : ℝ) (f : Wave .d3 L) :=
  labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ f
    (traceLoss .d3 L l τ Finset.univ f Finset.univ)

/-- A single sample gives the three expectations needed by the cube budget. -/
private theorem refSample (hτ : 0 < τ) (hn : nsq f = 1) (K : Cells .d3 L R w)
    (η : ℝ) (U : Observable .d3 L l τ) (hu : SummableLabel l τ Finset.univ f U) :
    ∃ X : Sample l τ Finset.univ f,
      X.avg U = labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ f U ∧
      X.avg (traceLoss .d3 L l τ Finset.univ f Finset.univ) = refLoss l τ f ∧
      X.avg (betaObs l K τ η Finset.univ f Finset.univ) = bad l K τ η f Finset.univ := by
  let F : Fin 3 → Observable .d3 L l τ :=
    ![U, traceLoss .d3 L l τ Finset.univ f Finset.univ,
      betaObs l K τ η Finset.univ f Finset.univ]
  have hi (j) : SummableLabel l τ Finset.univ f (F j) := by
    intro v s
    let φ := readWave .d3 L l τ v Finset.univ s f
    let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
    fin_cases j
    · exact hu v s
    · exact integrable_raw_localTrace (l := l) v φ (Finset.univ \ Ω)
    · exact integrable_spinLabelWeight_untruncBadCharge (l := l) K (2*η) v Ω Finset.univ φ
  obtain ⟨X, hx⟩ := sample_exact hτ hn (unifSiteLaw .d3 L) Finset.univ F hi
  exact ⟨X, hx 0, hx 1, hx 2⟩

variable {K : Cells .d3 L R w} {D : Grid .d3 L q} {W : Window} {C₂ c cp c₀ : ℝ}
    {T : Pair .d3 L → Sites .d3 L → ℝ}

/-- The physical bad charge uses the original kernel. Cutting to the
low-exchange cells incurs only the measured trace loss. -/
theorem bad_le (hR : 1 ≤ R) (hw : 8 ≤ w) (hs : w ≤ 3*((q:ℝ)/R))
    (hc : 0 < c) (hc₀ : 0 < c₀) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hξ : 0 < ξ)
    (ht : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b c cp c₀ ξ T)
    (hτ : 0 < τ) (hn : nsq f = 1) (hη : 0 < η) (l : ℕ) :
    (c*c₀/2) * bad l K τ η f Finset.univ ≤
      labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ f (refEnergyObs l W R μ δ τ f) +
      ξ*vol .d3 R (Finset.univ : Region .d3 L) + (c*c₀/2 * Exterior.factor w η) * refLoss l τ f := by
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have hwr : 1 ≤ w*R := one_le_mul_of_one_le_of_one_le (by linarith) hR
  obtain ⟨X,hcost,hl,hb⟩ := refSample hτ hn K η _ (refEnergy_integrable l W R μ δ τ f)
  rw [← hb,← hl,← hcost]
  let V := vol .d3 R (Finset.univ : Region .d3 L)
  unfold Sample.avg
  rw [← Law.mean_scale,← Law.mean_scale,← X.ν.mean_const (ξ*V),← Law.mean_add,← Law.mean_add]
  apply X.ν.mean_le
  intro i _
  let Ω := lowExchangeRegion .d3 L l τ (X.v i) Finset.univ (X.s i)
  let φ := readWave .d3 L l τ (X.v i) Finset.univ (X.s i) f
  have hraw := untruncBadCharge_pointwise_le (l := l) hr hw' hwr
    (by positivity : 0 < 2*η) K (X.v i) Ω Finset.univ φ (X.ω i)
  dsimp only at hraw
  have hall : thicken .d3 (21*w*R) (Finset.univ : Region .d3 L) = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Crude.self_subset_thicken (by positivity)
      Finset.univ (Finset.mem_univ x)
  rw [hall,show 2*η/2 = η by ring] at hraw
  refine (mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ c*c₀/2)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add_left (cut_budget hr hs hc hc₀ hd hd' hξ ht (X.cut i)) _

end WeakExchange.Flex
