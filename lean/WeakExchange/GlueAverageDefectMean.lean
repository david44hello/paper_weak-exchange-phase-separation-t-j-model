-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectMove
public import WeakExchange.GlueAverageDefectWindow
import Mathlib

/-! # Corner independence of the two physical translated fractions -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

variable {L q l N : ℕ} [NeZero L] [NeZero N] {R w J m μ b τ η δ ξ : ℝ}
    {f : Wave .d3 L}

open Outside MeasureTheory
open HubbardDoping.Body (allMeasure)

lemma mean_perm (e : Sites .d3 L ≃ Sites .d3 L) (F : Sites .d3 L → ℝ) :
    (unifSiteLaw .d3 L).mean (fun x => F (e x)) = (unifSiteLaw .d3 L).mean F := by
  unfold Law.mean
  exact Equiv.sum_comp e (fun t => (1/(torusSites .d3 L:ℝ)) * F t)

lemma mean_move (l : ℕ) (t r : Sites .d3 L) (f : Wave .d3 L)
    (F G : Observable .d3 L N)
    (h : ∀ v s ω, F v s ω = G (r+v) s (labelsEquiv (tr r) ω)) :
    mean l N (shift (t+r) f) F = mean l N (shift t f) G := by
  unfold mean labelMean
  conv_rhs => rw [← mean_perm (tr r)]
  unfold Law.mean
  refine Finset.sum_congr rfl fun v _ => congrArg (fun u => _ * u) ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← (keepLabels (tr r)).integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp only
  rw [weight_cov r (rel t r) v s ω l (shift_rel t r f) (rel_sq t r),h]
  rfl

lemma translated_move (r : Sites .d3 L) (f : Wave .d3 L)
    (F : Wave .d3 L → Region .d3 L → ℝ) (Y : Region .d3 L)
    (h : ∀ t, F (shift (t+r) f) Y = F (shift t f) (move r Y)) :
    translated f F (move r Y) = translated f F Y := by
  unfold translated
  simp_rw [← h]
  exact mean_perm (Equiv.addRight r) (fun t => F (shift t f) Y)

theorem corner_invariance (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0) (l N : ℕ) [NeZero N]
    (τ η : ℝ) (f : Wave .d3 L) {z a : Sites .d3 L}
    (hz : z ∈ corners .d3 L q) (ha : a ∈ corners .d3 L q) :
    translated f (bad l N K τ η) (enlarged .d3 L q z) =
      translated f (bad l N K τ η) (enlarged .d3 L q a) ∧
    translated f (emptyVol l N K τ η) (enlarged .d3 L q z) =
      translated f (emptyVol l N K τ η) (enlarged .d3 L q a) := by
  have hr : z-a ∈ corners .d3 L K.k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i =>
      hk.trans ((Finset.mem_filter.mp (corner_sub D.divides hz ha)).2 i)⟩
  let Y := enlarged .d3 L q a
  rw [move_enlarged D hL hz ha]
  constructor
  · exact translated_move _ _ _ _ fun t =>
      mean_move l t (z-a) f _ _ (fun v s ω => (obs_move hK hr Y l τ η t v s ω f).1)
  · exact translated_move _ _ _ _ fun t =>
      mean_move l t (z-a) f _ _ (fun v s ω => (obs_move hK hr Y l τ η t v s ω f).2)

def badFraction (q l N : ℕ) [NeZero N] (K : Cells .d3 L R w) (τ η : ℝ)
    (f : Wave .d3 L) (a : Sites .d3 L) :=
  fraction R f (bad l N K τ η) (enlarged .d3 L q a)

def emptyFraction (q l N : ℕ) [NeZero N] (K : Cells .d3 L R w) (τ η : ℝ)
    (f : Wave .d3 L) (a : Sites .d3 L) :=
  fraction R f (emptyVol l N K τ η) (enlarged .d3 L q a)

lemma fractions_eq (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0) (l N : ℕ) [NeZero N]
    (τ η : ℝ) (f : Wave .d3 L) {z a : Sites .d3 L}
    (hz : z ∈ corners .d3 L q) (ha : a ∈ corners .d3 L q) :
    badFraction q l N K τ η f z = badFraction q l N K τ η f a ∧
    emptyFraction q l N K τ η f z = emptyFraction q l N K τ η f a := by
  have hc := corner_invariance D K hL hk hK l N τ η f hz ha
  simp only [badFraction,emptyFraction,fraction,hc.1,hc.2,
    window_volume D R hL hz,window_volume D R hL ha,and_self]

/-- With every cube marked unread, these are exactly the two observables
used by the exterior gluing estimate, averaged over translations. -/
lemma exterior_fractions (hq : 0 < q) (l N : ℕ) [NeZero N]
    (K : Cells .d3 L R w) (τ η : ℝ) (f : Wave .d3 L) (a : Sites .d3 L) :
    let ν := unifSiteLaw .d3 L
    let Y := enlarged .d3 L q a
    badFraction q l N K τ η f a =
      ν.mean (fun t => Exterior.beta q l N K τ η (fun _ => .unread) (shift t f) a) / vol .d3 R Y ∧
    emptyFraction q l N K τ η f a =
      ν.mean (fun t => Exterior.empty q l N K τ η (fun _ => .unread) (shift t f) a) / vol .d3 R Y := by
  simp only [Exterior.beta,betaMean,Exterior.empty,zone hq]
  exact ⟨rfl,rfl⟩

theorem local_charges (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hN : 2 ≤ N) (hn : nsq f = 1) {Cw : ℝ} (hw : 0 < Cw)
    (h : ∀ t, let V := vol .d3 R (Finset.univ : Region .d3 L)
      Cw * bad l N K τ η (shift t f) Finset.univ ≤ (1/w)*V ∧
      emptyVol l N K τ η (shift t f) Finset.univ ≤ 12*b*V)
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    Cw * badFraction q l N K τ η f a ≤ 1/w ∧
    emptyFraction q l N K τ η f a ≤ 12*b := by
  have hsum (t) := sum_windows D K hR hN ((shift_nsq t f).trans hn) l τ η
  have hc z hz := corner_invariance D K hL hk hK l N τ η f (z := z) hz ha
  constructor
  · refine localize D hR hL (bad l N K τ η) ha (fun z hz => (hc z hz).1) ?_
    intro t
    refine (mul_le_mul_of_nonneg_left (hsum t).1 hw.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h t).1 (by norm_num)
  · rw [← one_mul (emptyFraction _ _ _ _ _ _ _ _)]
    refine localize D hR hL (emptyVol l N K τ η) ha (fun z hz => (hc z hz).2) ?_
    intro t
    rw [one_mul]
    exact (hsum t).2.trans (mul_le_mul_of_nonneg_left (h t).2 (by norm_num))

end WeakExchange.GlueAverage.Defect
