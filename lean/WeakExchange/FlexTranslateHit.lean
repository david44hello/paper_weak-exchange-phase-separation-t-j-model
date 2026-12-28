-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexTranslateDensity
public import WeakExchange.FlexMoments
public import WeakExchange.GlueAverageDefectMean
import all WeakExchange.FlexMoments
import all WeakExchange.OutsideCells
import all WeakExchange.OutsideSurface
import Mathlib

/-! # Covariance of a single raw bad charge on an arbitrary test region -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label)
open HubbardDoping.Body (allMeasure)
open Outside (unifSiteLaw untruncFull untruncEmpty untruncBad)
open GlueAverage
open GlueAverage.Defect (tr move labelsEquiv keepLabels mean_perm trace_move full_move empty_move)

variable [Mesh] {L l : ℕ} [NeZero L] {τ : ℝ} {r : Sites .d3 L} {f g : Wave .d3 L}

/-- The sum over all outcomes at one fixed translate of the mesh. -/
def labelAt (l : ℕ) (τ : ℝ) (f : Wave .d3 L) (F : Observable .d3 L l τ)
    (v : Sites .d3 L) : ℝ :=
  ∑ s : Outcome .d3 L l τ v,
    ∫ ω, spinLabelWeight .d3 L l v (readWave .d3 L l τ v Finset.univ s f) ω * F v s ω
      ∂allMeasure (Sites .d3 L) (Sites .d3 L)

lemma WaveMove.labelAt_move (H : WaveMove r f g) (F G : Observable .d3 L l τ)
    (v : Sites .d3 L)
    (h : ∀ s ω, F v s ω = G (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω)) :
    labelAt l τ f F v = labelAt l τ g G (r+v) := by
  unfold labelAt
  conv_rhs => rw [← (moveOutcome l τ r v).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← (keepLabels (tr r)).integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp only
  rw [H.weight_cov v s ω,h]

/-- Covariance of any transported observable, with the full spatial mask. -/
lemma WaveMove.mean_move (H : WaveMove r f g) (F G : Observable .d3 L l τ)
    (h : ∀ v s ω, F v s ω = G (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω)) :
    labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ f F =
      labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ g G := by
  change (unifSiteLaw .d3 L).mean (labelAt l τ f F) =
    (unifSiteLaw .d3 L).mean (labelAt l τ g G)
  conv_rhs => rw [← mean_perm (tr r)]
  exact congrArg (unifSiteLaw .d3 L).mean (funext fun v => H.labelAt_move F G v (h v))

/-- A single summand of the untruncated bad charge. Here η is the actual
test threshold, so the charge in the gluing estimate uses this at 2*η. -/
def hitObs (l : ℕ) (τ R η : ℝ) (g : Wave .d3 L) (B : Region .d3 L) :
    Observable .d3 L l τ := fun v s ω =>
  open Classical in
  let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
  let p := readRaw l τ v s ω g
  if untruncBad R η Ω p B then 1 + p.localTrace B else 0

/-- The charge on B averaged over the mesh translation, smooth outcomes and labels. -/
def hit (l : ℕ) (τ R η : ℝ) (g : Wave .d3 L) (B : Region .d3 L) : ℝ :=
  labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ g (hitObs l τ R η g B)

lemma summable_hitObs (l : ℕ) (τ R η : ℝ) (g : Wave .d3 L) (B : Region .d3 L) :
    SummableLabel l τ Finset.univ g (hitObs l τ R η g B) := by
  intro v s
  let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
  let φ := readWave .d3 L l τ v Finset.univ s g
  let p := fun ω => readRaw l τ v s ω g
  have hΓ (a b) : Measurable fun ω => (p ω).Γ a b := by
    simpa only [p,readRaw,rawPair_Γ] using measurable_rawDensityMatrix (l := l) v φ a b
  have htr : Measurable fun ω => (p ω).localTrace B :=
    Finset.measurable_sum B fun x _ => Finset.measurable_sum _ fun i _ =>
      Complex.continuous_re.measurable.comp (hΓ (x,i) (x,i))
  have hf : MeasurableSet {ω | untruncFull R η Ω (p ω) B} :=
    Outside.measurableSet_untruncFull_family R η Ω B (fun ω => (p ω).χ)
      (measurable_labelSpinor (l := l) v) (fun ω => (p ω).Γ) hΓ
  have he : MeasurableSet {ω | untruncEmpty R η Ω (p ω) B} := by
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ Dim.d3.toNat ≤ η
    · simpa only [untruncEmpty,hc,true_and] using
        (measurableSet_le htr (measurable_const (a := η)))
    · simp [untruncEmpty,hc]
  have hb : MeasurableSet {ω | untruncBad R η Ω (p ω) B} := hf.compl.inter he.compl
  have hm : Measurable (hitObs l τ R η g B v s) :=
    Measurable.ite hb (measurable_const.add htr) measurable_const
  refine integrable_weighted_bounded (l := l) v φ hm
    (show 0 ≤ 1 + (B.card : ℝ) by positivity) fun ω => ?_
  have ht := Outside.pair_localTrace_nonneg_le (p ω) B
  unfold hitObs
  dsimp only
  split
  · rw [abs_of_nonneg (add_nonneg zero_le_one ht.1)]
    exact add_le_add le_rfl ht.2
  · rw [abs_zero]
    positivity

lemma WaveMove.hitObs_move (H : WaveMove r f g) (R η : ℝ) (B : Region .d3 L)
    (v : Sites .d3 L) (s : Outcome .d3 L l τ v) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    hitObs l τ R η f B v s ω =
      hitObs l τ R η g (move r B) (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω) := by
  classical
  have h := H.gamma_move v s ω
  have hc := chi_move r f g v s ω
  unfold hitObs
  dsimp only
  rw [move_low,trace_move h]
  exact if_congr (and_congr (not_congr (full_move h hc _ _))
    (not_congr (empty_move h _ _))) rfl rfl

lemma WaveMove.hit_move (H : WaveMove r f g) (l : ℕ) (τ R η : ℝ) (B : Region .d3 L) :
    hit l τ R η f B = hit l τ R η g (move r B) :=
  H.mean_move _ _ (H.hitObs_move R η B)

theorem hitAt_shift (l : ℕ) (τ R η : ℝ) (t : Sites .d3 L) (g : Wave .d3 L)
    (B : Region .d3 L) (v : Sites .d3 L) :
    labelAt l τ (shift t g) (hitObs l τ R η (shift t g) B) v =
      labelAt l τ g (hitObs l τ R η g (move t B)) (t+v) :=
  (WaveMove.shifted t g).labelAt_move _ _ v ((WaveMove.shifted t g).hitObs_move R η B v)

/-- Since shift t reads the original wave at t+x, the original test region
is t+B. This holds for every B and t with no grid alignment assumption. -/
theorem hit_shift (l : ℕ) (τ R η : ℝ) (t : Sites .d3 L) (g : Wave .d3 L)
    (B : Region .d3 L) :
    hit l τ R η (shift t g) B = hit l τ R η g (move t B) :=
  (WaveMove.shifted t g).hit_move l τ R η B

/-- Equivalently, translate the test region together with the wave. -/
theorem hit_shift_back (l : ℕ) (τ R η : ℝ) (t : Sites .d3 L) (g : Wave .d3 L)
    (B : Region .d3 L) :
    hit l τ R η (shift t g) (move (-t) B) = hit l τ R η g B := by
  have h0 : move 0 B = B := by
    ext x
    simpa only [zero_add] using GlueAverage.Defect.mem_move 0 x B
  rw [hit_shift,GlueAverage.Defect.move_move,add_neg_cancel,h0]

end WeakExchange.Flex
