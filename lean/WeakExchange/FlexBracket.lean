-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexFlip
public import WeakExchange.FlexDip
public import WeakExchange.FlexBonds
public import WeakExchange.FlexPotential
public import WeakExchange.FlexBodyDefs
public import HubbardTexture.Body.Bracket
import all HubbardDoping.Body.Bonds
import all HubbardTexture.Body.Bracket
import all WeakExchange.FlexPotential
import Mathlib

/-! # Averaging the rectangular one-body bracket -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable [Mesh]

lemma br_grad_arith {p A k ki F D : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1.8821) (hF : 0 ≤ F) (hk : 0 ≤ k) (hki : ki ≤ k)
    (h1 : F ≤ ki) (hD : D ≤ 48 * F) (h0 : F - p * D + A ≤ ki) : A ≤ 92 * k := by
  have e1 : p * D ≤ p * (48 * F) := mul_le_mul_of_nonneg_left hD hp
  have e2 : p * F ≤ 1.8821 * F := mul_le_mul_of_nonneg_right hp' hF
  linarith

section Meas

variable {L : ℕ} [NeZero L]

private lemma br_meas_flipped (l : ℕ) (v y : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Flipped l v ω y :=
  measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_label_set (V := T3 L) (cellIdx l v y) (fun B => y ∈ B))

private lemma br_meas_isolated (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (y : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Isolated b l v Y ω y := by
  unfold Isolated
  exact Measurable.forall fun z => Measurable.imp measurable_const
    (Measurable.and measurable_const (Measurable.and measurable_const
      (Measurable.imp measurable_const (br_meas_flipped l v z).not)))

private lemma br_meas_weakB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => WeakB κ l v Y ω a x := by
  unfold WeakB
  exact Measurable.and measurable_const (Measurable.and (br_meas_flipped l v x).not
    (Measurable.and (br_meas_flipped l v (x + ee a)).not
      (measurableSet_setOfPred.1 (main_measurable_weakWall κ l v Y (cellIdx l v x) (cellIdx l v (x + ee a))))))

private lemma br_meas_dropB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => DropB κ l v Y ω a x := by
  unfold DropB
  exact Measurable.and (measurableSet_setOfPred.1 (Flex.measurable_freeBond l v a x)).not
    (br_meas_weakB κ l v Y a x).not

private lemma br_meas_marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Marked b κ l v Y ω x := by
  unfold Marked
  exact Measurable.and (br_meas_flipped l v x).not (Measurable.exists fun a => Measurable.or
    (Measurable.and (br_meas_dropB κ l v Y a x)
      (Measurable.and (br_meas_flipped l v (x + ee a)) (br_meas_isolated b l v Y (x + ee a))).not)
    (Measurable.and (br_meas_dropB κ l v Y a (x - ee a))
      (Measurable.and (br_meas_flipped l v (x - ee a)) (br_meas_isolated b l v Y (x - ee a))).not))

private lemma br_meas_phase (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => bondPhase l v ω a x := by
  by_cases h : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · have e : (fun ω : T3 L → Label (T3 L) => bondPhase l v ω a x) = fun _ => 1 := by
      funext ω
      unfold bondPhase
      rw [ite_eq_left h]
    rw [e]
    exact measurable_const
  · have e : (fun ω : T3 L → Label (T3 L) => bondPhase l v ω a x) = fun ω =>
        (fun p : Label (T3 L) × Label (T3 L) => wallPhase (dirVec p.1.1) (dirVec p.2.1))
          (ω (cellIdx l v x), ω (cellIdx l v (x + Pi.single a 1))) := by
      funext ω
      unfold bondPhase
      rw [ite_eq_right h]
    rw [e]
    exact HubbardDoping.Body.measurable_pair_apply _ HubbardDoping.Body.measurable_wallPhase _ _

omit [NeZero L] in
private lemma br_phase_le (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) :
    ‖bondPhase l v ω a x‖ ≤ 1 := by
  unfold bondPhase
  split_ifs
  · exact le_of_eq norm_one
  · exact HubbardDoping.Body.norm_wallPhase_le _ _

private lemma br_meas_ampl (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => amplAt l v Y g ω x := by
  unfold amplAt
  exact HubbardDoping.Body.measurable_ampl _ _ _

private lemma br_int_ampl (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g)
    (x : T3 L) : Integrable (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure (T3 L) (T3 L)) := by
  unfold amplAt
  exact (HubbardDoping.Body.integral_ampl _ _ _ (hg.2 x)).1

private lemma br_sq_le {A c p : ℂ} (hp : ‖p‖ ≤ 1) : ‖A - p * c‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 : ‖A - p * c‖ ≤ ‖A‖ + ‖c‖ := by
    have h2 : ‖p * c‖ ≤ ‖c‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hp
    have h3 := norm_sub_le A (p * c)
    linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A‖ - ‖c‖)]

open Classical in
private lemma br_int_weak (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 3) (x : T3 L) :
    Integrable (fun ω => if WeakB κ l v Y ω a x then
      ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T3 L) (T3 L)) := by
  refine (HubbardDoping.Body.dominated_integral (allMeasure (T3 L) (T3 L)) _
    (fun ω => ‖amplAt l v Y g ω (x + ee a)‖ ^ 2)
    (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) ?_ ?_ (br_int_ampl l v Y g hg _) (br_int_ampl l v Y g hg _) ?_
    _ _ rfl le_rfl).1
  · exact HubbardDoping.Body.measurable_ite_sq _ (measurableSet_setOfPred.2 (br_meas_weakB κ l v Y a x)) _ _ _
      (br_meas_ampl l v Y g (x + ee a)) (br_meas_phase l v a x) (br_meas_ampl l v Y g x)
  · intro ω
    split_ifs
    · positivity
    · exact le_rfl
  · intro ω
    split_ifs
    · exact br_sq_le (br_phase_le l v ω a x)
    · positivity

open Classical in
private lemma br_int_marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (x : T3 L) :
    Integrable (fun ω => if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T3 L) (T3 L)) := by
  unfold amplAt
  exact (HubbardDoping.Body.restricted_ampl_integral _ _ _ (hg.2 x) _
    (measurableSet_setOfPred.2 (br_meas_marked b κ l v Y x))).1

end Meas
section Sums

variable {L : ℕ} [NeZero L]

def brF (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

def brD (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

def brG (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L)

open Classical in
def brW (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
    ‖amplAt l v Y (g Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

open Classical in
def brM (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

def brV (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (g Y) ω x‖ ^ 2
    ∂allMeasure (T3 L) (T3 L)

open Classical in
def brKi (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0

lemma br_free_nonneg (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : 0 ≤ brF l v g := by
  unfold brF
  exact Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => freeE_nonneg l v ω _

open Classical in
/-- Proposition 4.4, summed over `Y`. -/
lemma br_hops (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    brF l v g - (1 - δ) * kap0 * brD b l v g + (1 - δ) * alpha3 * brG b l v g ≤ brKi l v g := by
  have h : ∀ Y : Finset (T3 L),
      ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L) -
          (1 - δ) * kap0 * ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L) +
        (1 - δ) * alpha3 * ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L) ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0 := by
    intro Y
    obtain ⟨i1, i2, _, i4⟩ := prop_4_4 b l hb hl hL v Y (g Y) (hg Y) δ hδ hδ1
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul] at i4
    exact i4
  have hs := Finset.sum_le_sum fun Y (_ : Y ∈ (Finset.univ : Finset (Finset (T3 L)))) => h Y
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  exact hs

lemma br_dip (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) :
    brD b l v g ≤ 48 * brF l v g := by
  unfold brD brF
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  obtain ⟨i1, i2, _, _⟩ := prop_4_4 b l hb hl hL v Y (g Y) (hg Y) 0 le_rfl zero_le_one
  rw [← integral_const_mul]
  exact integral_mono i2 (i1.const_mul _) fun ω => dipE_le_freeE b l hb hL v Y ω _

private lemma br_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (h : Integrable φ μ)
    (h' : Integrable ψ μ) : Integrable (fun ω => φ ω + ψ ω) μ := h.add h'

private lemma br_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (h : Integrable φ μ)
    (h' : Integrable ψ μ) : Integrable (fun ω => φ ω - ψ ω) μ := h.sub h'

open Classical in
/-- The integral of the bracket for one `Y`. -/
lemma br_one (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (δ κ w β₁ : ℝ)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y g ω) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure (T3 L) (T3 L)) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y g ω) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) ∂allMeasure (T3 L) (T3 L) =
    ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) -
      (1 - δ) * kap0 * ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
      w * (∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L)) +
      β₁ * (∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure (T3 L) (T3 L)) +
      alpha3 * ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 ∂allMeasure (T3 L) (T3 L) := by
  obtain ⟨i1, i2, _, _⟩ := prop_4_4 b l hb hl hL v Y g hg 0 le_rfl zero_le_one
  have w0 := br_int_weak κ l v Y g hg
  have m0 := br_int_marked b κ l v Y g hg
  have p0 := integrable_potV κ l v Y g hg
  have w1 := fun a => integrable_finsetSum Finset.univ fun x _ => w0 a x
  have w2 := integrable_finsetSum Finset.univ fun a _ => w1 a
  have m1 := integrable_finsetSum Finset.univ fun x _ => m0 x
  have p1 := fun a => integrable_finsetSum Finset.univ fun x _ => p0 a x
  have p2 := integrable_finsetSum Finset.univ fun a _ => p1 a
  have j1 := br_sub i1 (i2.const_mul ((1 - δ) * kap0))
  have j2 := br_add j1 (w2.const_mul w)
  have j3 := br_add j2 (m1.const_mul β₁)
  have j4 := br_add j3 (p2.const_mul alpha3)
  refine ⟨j4, ?_⟩
  have ew := integral_finsetSum Finset.univ fun a _ => w1 a
  have ew' := fun a => integral_finsetSum Finset.univ fun x _ => w0 a x
  have em := integral_finsetSum Finset.univ fun x _ => m0 x
  have ep := integral_finsetSum Finset.univ fun a _ => p1 a
  have ep' := fun a => integral_finsetSum Finset.univ fun x _ => p0 a x
  rw [integral_add j3 (p2.const_mul alpha3), integral_add j2 (m1.const_mul β₁), integral_add j1 (w2.const_mul w),
    integral_sub i1 (i2.const_mul ((1 - δ) * kap0)), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ew, em, ep]
  simp only [ew', ep']

end Sums

end WeakExchange.Flex
