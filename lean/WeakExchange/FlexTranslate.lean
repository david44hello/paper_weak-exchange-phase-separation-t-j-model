-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexTranslateHit
public import WeakExchange.FlexRefBad
import Mathlib

/-! # Translation covariance and localization of the full smooth bad charge -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label)
open Outside (unifSiteLaw)
open GlueAverage
open GlueAverage.Defect (tr move labelsEquiv translated fraction)

variable [Mesh] {L q l : ℕ} [NeZero L] {R w τ η : ℝ} {f g : Wave .d3 L}
    {K : Cells .d3 L R w} {r : Sites .d3 L}

/-- The full smooth reading tests the raw, untruncated matrix at threshold 2*η. -/
lemma WaveMove.obs_move (H : WaveMove r f g) (hk : K.offset = 0)
    (hr : r ∈ corners .d3 L K.k) (Y : Region .d3 L) (η : ℝ)
    (v : Sites .d3 L) (s : Outcome .d3 L l τ v) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    betaObs l K τ η Finset.univ f Y v s ω =
      betaObs l K τ η Finset.univ g (move r Y) (r+v) (moveOutcome l τ r v s)
        (labelsEquiv (tr r) ω) := by
  unfold betaObs
  rw [move_low]
  exact (Defect.charge_move (H.gamma_move v s ω) (chi_move r f g v s ω) hk hr _ _ _).1

lemma WaveMove.bad_move (H : WaveMove r f g) (hk : K.offset = 0)
    (hr : r ∈ corners .d3 L K.k) (l : ℕ) (τ η : ℝ) (Y : Region .d3 L) :
    bad l K τ η f Y = bad l K τ η g (move r Y) :=
  H.mean_move _ _ (H.obs_move hk hr Y η)

theorem bad_shift (hk : K.offset = 0) (hr : r ∈ corners .d3 L K.k)
    (l : ℕ) (τ η : ℝ) (f : Wave .d3 L) (Y : Region .d3 L) :
    bad l K τ η (shift r f) Y = bad l K τ η f (move r Y) :=
  (WaveMove.shifted r f).bad_move hk hr l τ η Y

/-- The relative gauge compares two shifted waves without assuming a group law
for the choices of vacancy signs. -/
lemma translated_move (hk : K.offset = 0) (hr : r ∈ corners .d3 L K.k)
    (l : ℕ) (τ η : ℝ) (f : Wave .d3 L) (Y : Region .d3 L) :
    translated f (bad l K τ η) (move r Y) = translated f (bad l K τ η) Y :=
  Defect.translated_move r f _ Y fun t =>
    (WaveMove.relative t r f).bad_move hk hr l τ η Y

theorem corner_invariance (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0) (l : ℕ)
    (τ η : ℝ) (f : Wave .d3 L) {z a : Sites .d3 L}
    (hz : z ∈ corners .d3 L q) (ha : a ∈ corners .d3 L q) :
    translated f (bad l K τ η) (enlarged .d3 L q z) =
      translated f (bad l K τ η) (enlarged .d3 L q a) := by
  have hr : z-a ∈ corners .d3 L K.k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      hk.trans ((Finset.mem_filter.mp (Defect.corner_sub D.divides hz ha)).2 i)⟩
  rw [Defect.move_enlarged D hL hz ha]
  exact translated_move hK hr l τ η f _

def badFraction (q l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : Wave .d3 L) (a : Sites .d3 L) :=
  fraction R f (bad l K τ η) (enlarged .d3 L q a)

lemma fractions_eq (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0) (l : ℕ)
    (τ η : ℝ) (f : Wave .d3 L) {z a : Sites .d3 L}
    (hz : z ∈ corners .d3 L q) (ha : a ∈ corners .d3 L q) :
    badFraction q l K τ η f z = badFraction q l K τ η f a := by
  rw [badFraction,badFraction,fraction,fraction,corner_invariance D K hL hk hK l τ η f hz ha,
    Defect.window_volume D R hL hz,Defect.window_volume D R hL ha]

lemma badFraction_eq_betaMean (hq : 0 < q) (l : ℕ) (K : Cells .d3 L R w)
    (τ η : ℝ) (f : Wave .d3 L) (a : Sites .d3 L) :
    let ν := unifSiteLaw .d3 L
    badFraction q l K τ η f a =
      ν.mean (fun t => betaMean l q ν K τ η (fun _ => .unread) (shift t f) a) /
        vol .d3 R (enlarged .d3 L q a) := by
  simp only [betaMean,Defect.zone hq]
  rfl

/-- Integrability of each single test permits interchanging the label integral
and the finite sum over cells, without a normalization assumption on f. -/
lemma bad_eq_sum_hit (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : Wave .d3 L) (Y : Region .d3 L) :
    bad l K τ η f Y = ∑ z ∈ K.inside Y, hit l τ R (2*η) f (K.large z) := by
  unfold bad hit labelMean
  rw [← Law.mean_sum]
  refine congrArg (unifSiteLaw .d3 L).mean (funext fun v => ?_)
  rw [Finset.sum_comm (s := K.inside Y)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_finsetSum (K.inside Y) fun z _ => summable_hitObs l τ R (2*η) f (K.large z) v s]
  simp only [betaObs,Outside.untruncBadCharge,Finset.mul_sum]
  rfl

lemma hit_nonneg (l : ℕ) (τ R η : ℝ) (f : Wave .d3 L) (B : Region .d3 L) :
    0 ≤ hit l τ R η f B := by
  unfold hit labelMean
  refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
    (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
      mul_nonneg (spinLabelWeight_nonneg ..) ?_)
  unfold hitObs
  dsimp only
  split
  · exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..)
  · exact le_rfl

lemma badFraction_nonneg (hR : 0 < R) (K : Cells .d3 L R w) (q l : ℕ)
    (τ η : ℝ) (f : Wave .d3 L) (a : Sites .d3 L) : 0 ≤ badFraction q l K τ η f a := by
  refine div_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg
    ((unifSiteLaw .d3 L).nonnegative t) ?_) (by unfold vol; positivity)
  dsimp only
  rw [bad_eq_sum_hit]
  exact Finset.sum_nonneg fun _ _ => hit_nonneg ..

theorem sum_windows (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (l : ℕ) (τ η : ℝ) (f : Wave .d3 L) :
    (∑ z ∈ corners .d3 L q, bad l K τ η f (enlarged .d3 L q z)) ≤
      27 * bad l K τ η f Finset.univ := by
  simp_rw [bad_eq_sum_hit]
  exact Defect.sum_inside D K (fun z => hit l τ R (2*η) f (K.large z)) fun _ => hit_nonneg ..

/-- A global bound for every shifted wave gives the same density bound in
each enlarged cube of the aligned grid. -/
theorem local_charges (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) {Cw : ℝ} (hw : 0 < Cw)
    (h : ∀ t, Cw * bad l K τ η (shift t f) Finset.univ ≤
      (1/w) * vol .d3 R (Finset.univ : Region .d3 L))
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    Cw * badFraction q l K τ η f a ≤ 1/w := by
  refine Defect.localize D hR hL (bad l K τ η) ha
    (fun z hz => corner_invariance D K hL hk hK l τ η f hz ha) ?_
  intro t
  refine (mul_le_mul_of_nonneg_left (sum_windows D K l τ η (shift t f)) hw.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h t) (by norm_num)

end WeakExchange.Flex
