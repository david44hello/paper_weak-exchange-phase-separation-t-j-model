-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedMarksWall
public import WeakExchange.ExteriorLengths
import Mathlib

/-!
# Fixed-shift marked-sites estimate (`sumM`) at every cell shift

This module combines:
1. the pointwise and hole-sector decomposition `sumM_family_le` (`FixedMarksPointwise`),
2. the sharp `ℓ_∞`-box cutoff-weighted singlet loop bound `sum_phi_sq_global_singlets_le`
   (`FixedMarksLoops`), and
3. the fixed-shift 1D vacancy-shift wall-tail bound `wallTouch_nearBallSinglets_le`
   (`FixedMarksWall`)

to prove the second test of `WeakExchange.FixedShift.tests` (marked sites) at **every** shift `v`
for arbitrary fixed positive `κ`, `b`, and `C₂`, `β₁ = C₂ / R`, `l = ⌈R^(9/20)⌉₊`
(`WeakExchange.Exterior.side R`), `q ≥ R`, and large `L`.

In this file:
* `sumM_nonClose_quantitative` proves the unconditional quantitative bound on all non-close-hole
  contributions to `sumM b κ l v (family g ϕ)`.
* `WeightedCloseHoleAt` and `WeightedCloseHoleBound` name the specific weighted close-hole input
  and record both its exact budget-level sufficient strength and its quantitative `O(l²)` form.
* `marked_test_of_closeHoleAt`, `marked_test_quantitative_of_closeHole`, and
  `marked_test_side_of_closeHole` derive the quantitative and specialized marked-sites bounds from
  that named close-hole input.

The close-hole estimate used below is supplied by `CloseWeight.marked_close`.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedMarks

open WeakExchange.Outside WeakExchange.FixedShift WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open HubbardTexture (T3 ee WeakWall WeakB DropB Marked Flipped Isolated cellAngle)
open MeasureTheory Filter
open scoped BigOperators

/-! ### Monotonicity of `sumM` in the wall threshold `κ` -/

section KappaMonotonicity

private lemma meas_flip_cell {L : ℕ} [NeZero L]
    (I : T3 L) (P : Finset (T3 L) → Prop) :
    Measurable fun ω : T3 L → Label (T3 L) => P (ω I).2 :=
  (show Measurable P from fun _ _ => trivial).comp
    (measurable_snd.comp (measurable_pi_apply I))

private lemma meas_cellAngle {L : ℕ} [NeZero L] (I I' : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => cellAngle ω I I' := by
  have hd : ∀ (J : T3 L) (k : Fin 2),
      Measurable fun ω : T3 L → Label (T3 L) => dirVec (ω J).1 k := fun J k =>
    (measurable_pi_apply k).comp
      (measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply J)))
  unfold cellAngle angle ip dotProduct
  refine measurable_const.sub ((Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2)
  exact (Complex.continuous_conj.measurable.comp (hd I k)).mul (hd I' k)

private lemma meas_flipped {L : ℕ} [NeZero L] (l : ℕ) (v y : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Flipped l v ω y :=
  meas_flip_cell (Body.cellIdx l v y) (fun B => y ∈ B)

private lemma meas_isolated {L : ℕ} [NeZero L]
    (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (y : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Isolated b l v Y ω y := by
  unfold Isolated
  exact Measurable.forall fun z => Measurable.imp measurable_const
    (Measurable.and measurable_const (Measurable.and measurable_const
      (Measurable.imp measurable_const (meas_flipped l v z).not)))

private lemma meas_freeBond {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => freeBond l v ω a x := by
  unfold freeBond
  exact Measurable.and measurable_const
    (Measurable.and (meas_flip_cell (Body.cellIdx l v x) (fun B => x ∉ B))
      (meas_flip_cell (Body.cellIdx l v x) (fun B => x + Pi.single a 1 ∉ B)))

private lemma meas_weakWall {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (I I' : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => WeakWall κ l v Y ω I I' := by
  unfold WeakWall
  exact Measurable.and measurable_const
    (Measurable.and (meas_flip_cell I (fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2))
      (Measurable.and (meas_flip_cell I' (fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2))
        (measurableSet_setOfPred.1
          (measurableSet_le (meas_cellAngle I I') measurable_const))))

private lemma meas_weakB {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => WeakB κ l v Y ω a x := by
  unfold WeakB
  exact Measurable.and measurable_const
    (Measurable.and (meas_flipped l v x).not
      (Measurable.and (meas_flipped l v (x + ee a)).not
        (meas_weakWall κ l v Y (Body.cellIdx l v x) (Body.cellIdx l v (x + ee a)))))

private lemma meas_dropB {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => DropB κ l v Y ω a x := by
  unfold DropB
  exact Measurable.and (meas_freeBond l v a x).not (meas_weakB κ l v Y a x).not

private lemma meas_marked {L : ℕ} [NeZero L]
    (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Marked b κ l v Y ω x := by
  unfold Marked
  exact Measurable.and (meas_flipped l v x).not
    (Measurable.exists fun a => Measurable.or
      (Measurable.and (meas_dropB κ l v Y a x)
        (Measurable.and (meas_flipped l v (x + ee a))
          (meas_isolated b l v Y (x + ee a))).not)
      (Measurable.and (meas_dropB κ l v Y a (x - ee a))
        (Measurable.and (meas_flipped l v (x - ee a))
          (meas_isolated b l v Y (x - ee a))).not))

open Classical in
private lemma integrable_marked_amplAt {L : ℕ} [NeZero L]
    (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) (x : T3 L) :
    Integrable (fun ω => if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T3 L) (T3 L)) := by
  have hbase : Integrable (fun ω : T3 L → Label (T3 L) => ‖amplAt l v Y g ω x‖ ^ 2)
      (allMeasure (T3 L) (T3 L)) := by
    unfold amplAt
    exact (HubbardDoping.Body.integral_ampl _ _ _ (hg.2 x)).1
  refine (hbase.indicator (measurableSet_setOfPred.2 (meas_marked b κ l v Y x))).congr ?_
  filter_upwards [] with ω
  simp [Set.indicator_apply]

private lemma marked_anti_kappa {L : ℕ} [NeZero L]
    {b l : ℕ} {κ₁ κ₂ : ℝ} (h0 : 0 ≤ κ₁) (h12 : κ₁ ≤ κ₂)
    {v : T3 L} {Y : Finset (T3 L)} {ω : T3 L → Label (T3 L)} {x : T3 L}
    (hm : Marked b κ₂ l v Y ω x) :
    Marked b κ₁ l v Y ω x := by
  have hsq : κ₁ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ h0 h12 2
  have hsq_l : κ₁ ^ 2 * (l : ℝ) ^ 2 ≤ κ₂ ^ 2 * (l : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hww : ∀ {I I' : T3 L}, WeakWall κ₁ l v Y ω I I' → WeakWall κ₂ l v Y ω I I' := by
    rintro I I' ⟨hY, hI, hI', hang⟩
    exact ⟨hY, hI.trans hsq_l, hI'.trans hsq_l, hang.trans hsq⟩
  have hwb : ∀ {a : Fin 3} {z : T3 L}, WeakB κ₁ l v Y ω a z → WeakB κ₂ l v Y ω a z := by
    rintro a z ⟨hc, hf1, hf2, hw⟩
    exact ⟨hc, hf1, hf2, hww hw⟩
  have hdb : ∀ {a : Fin 3} {z : T3 L}, DropB κ₂ l v Y ω a z → DropB κ₁ l v Y ω a z := by
    rintro a z ⟨hfree, hnwb⟩
    exact ⟨hfree, fun hw1 => hnwb (hwb hw1)⟩
  rcases hm with ⟨hnf, a, ⟨hd, hiso⟩ | ⟨hd, hiso⟩⟩
  · exact ⟨hnf, a, Or.inl ⟨hdb hd, hiso⟩⟩
  · exact ⟨hnf, a, Or.inr ⟨hdb hd, hiso⟩⟩

open Classical in
/-- Decreasing a nonnegative wall threshold `κ` can only enlarge the set of dropped bonds and
therefore can only increase `sumM`. -/
lemma sumM_anti_kappa {L : ℕ} [NeZero L]
    (b l : ℕ) {κ₁ κ₂ : ℝ} (h0 : 0 ≤ κ₁) (h12 : κ₁ ≤ κ₂)
    (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ) :
    sumM b κ₂ l v (family g ϕ) ≤ sumM b κ₁ l v (family g ϕ) := by
  let G := family g ϕ
  let v3 : T3 L := v
  unfold sumM
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
  have hgY : IsHoleFamily Y (G Y) := family_valid g ϕ Y
  refine MeasureTheory.integral_mono
    (integrable_marked_amplAt b κ₂ l v3 Y (G Y) hgY x)
    (integrable_marked_amplAt b κ₁ l v3 Y (G Y) hgY x)
    fun ω => ?_
  by_cases hm : Marked b κ₂ l v3 Y ω x
  · rw [ite_eq_left hm, ite_eq_left (marked_anti_kappa h0 h12 hm)]
  · rw [ite_eq_right hm]
    split_ifs <;> positivity

end KappaMonotonicity

/-! ### Unconditional bound on all non-close-hole terms in `sumM` -/

section NonCloseHoleBound

/-- Unconditional quantitative bound on `sumM b κ l v (family g ϕ)` separating the weighted
close-hole sum from the global singlet, global occupation, and wall-touching tail terms, valid
at **every** shift `v` and for **arbitrary** `0 < κ` and `b : ℕ`. -/
theorem sumM_nonClose_quantitative :
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ {L : ℕ} [NeZero L] (b l : ℕ) {κ r R lip : ℝ},
        5 ≤ l → 360 * l + 10 ≤ L → 0 < κ →
        ((5 * l + 3 : ℕ) : ℝ) ≤ r → 0 < R → 0 ≤ lip →
        ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ),
          (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
          ∀ (A : Region .d3 L),
            (∀ x, ϕ x ≠ 0 → x ∈ A) →
            (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
            ∀ (g : TJConf (Sites .d3 L) → ℂ),
              sumM b κ l v (family g ϕ) ≤
                (∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g) +
                (C_rem / (min κ 1) ^ 4) *
                  ((l : ℝ) ^ 2 *
                    ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
                      lip ^ 2 * occupation .d3 (thicken .d3 r A) g) +
                   occupation .d3 (thicken .d3 r A) g / (l : ℝ) ^ 6) := by
  obtain ⟨C₀, hC₀, hfam⟩ := sumM_family_le
  let C_glob : ℝ := 4 ^ 8 * nearBallGenConst + 6 * 27 * 4 ^ 5 * (24 * 76 ^ 2)
  have hCg_pos : 0 < C_glob := by
    have := nearBallGenConst_pos
    dsimp only [C_glob]; positivity
  have hwt_pos := wallTailConst_pos
  let C_rem : ℝ := C₀ * C_glob + C₀ + wallTailConst
  refine ⟨C_rem, by positivity, ?_⟩
  intro L _ b l κ r R lip hl hL hκ hr hR hlip0 v ϕ hϕ A hsupp hlip g
  let κ₁ : ℝ := min κ 1
  have hκ₁_pos : 0 < κ₁ := lt_min hκ zero_lt_one
  have hκ₁_le1 : κ₁ ≤ 1 := min_le_right κ 1
  have hκ₁_le : κ₁ ≤ κ := min_le_left κ 1
  have hlip' : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip :=
    fun x y h => hlip x y h
  have hmono := sumM_anti_kappa b l hκ₁_pos.le hκ₁_le v g ϕ
  have hdec := hfam b l κ₁ v ϕ g hl (by omega) hκ₁_pos hκ₁_le1
  have hr4 : ((4 * l + 3 : ℕ) : ℝ) ≤ r :=
    le_trans (by exact_mod_cast (show 4 * l + 3 ≤ 5 * l + 3 by omega)) hr
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hglob := sum_phi_sq_global_singlets_le (l := l) (by omega) (by omega)
    A hr4 hR hlip0 ϕ hsupp hlip' g
  have hwall := wallTouch_nearBallSinglets_le hl hL hκ₁_pos v A hr hR hlip0 ϕ hsupp hlip' g
  have hφ_abs : ∀ x, |ϕ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2
  have hocc_le : weightedOccupation ϕ g ≤ occupation .d3 (thicken .d3 r A) g :=
    weightedOccupation_le_occupation_of_supp ϕ hφ_abs (thicken .d3 r A)
      (fun x hx => Crude.self_subset_thicken hr0 A (hsupp x hx)) g
  let E : ℝ := (1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
    lip ^ 2 * occupation .d3 (thicken .d3 r A) g
  let O : ℝ := occupation .d3 (thicken .d3 r A) g
  have hE_nn : 0 ≤ E := by
    have := weightedKinetic_nonneg (d := .d3) R ϕ g
    have := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
    positivity
  have hO_nn : 0 ≤ O := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hocc_div : weightedOccupation ϕ g / (l : ℝ) ^ 6 ≤ O / (l : ℝ) ^ 6 :=
    div_le_div_of_nonneg_right hocc_le (by positivity)
  have hwall' : (wallTailConst / κ₁ ^ 2) * (l : ℝ) ^ 2 * E ≤
      (wallTailConst / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E) := by
    have hpow : κ₁ ^ 4 ≤ κ₁ ^ 2 := by
      have hsq1 : κ₁ ^ 2 ≤ 1 := by nlinarith
      have hsq0 : 0 ≤ κ₁ ^ 2 := sq_nonneg κ₁
      nlinarith
    have h1 : wallTailConst / κ₁ ^ 2 ≤ wallTailConst / κ₁ ^ 4 :=
      div_le_div_of_nonneg_left hwt_pos.le (pow_pos hκ₁_pos 4) hpow
    calc
      (wallTailConst / κ₁ ^ 2) * (l : ℝ) ^ 2 * E =
          (wallTailConst / κ₁ ^ 2) * ((l : ℝ) ^ 2 * E) := by ring
      _ ≤ (wallTailConst / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hmid :
      (C₀ / κ₁ ^ 4) *
        ((∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 +
         (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 +
         weightedOccupation ϕ g / (l : ℝ) ^ 6) ≤
      (C₀ / κ₁ ^ 4) * (C_glob * (l : ℝ) ^ 2 * E + O / (l : ℝ) ^ 6) :=
    mul_le_mul_of_nonneg_left (add_le_add hglob hocc_div) (by positivity)
  have hcomb :
      (C₀ / κ₁ ^ 4) * (C_glob * (l : ℝ) ^ 2 * E + O / (l : ℝ) ^ 6) +
        (wallTailConst / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E) ≤
      (C_rem / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E + O / (l : ℝ) ^ 6) := by
    have hdiff :
        (C_rem / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E + O / (l : ℝ) ^ 6) -
          ((C₀ / κ₁ ^ 4) * (C_glob * (l : ℝ) ^ 2 * E + O / (l : ℝ) ^ 6) +
            (wallTailConst / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E)) =
        (C₀ / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E) +
          ((C₀ * C_glob + wallTailConst) / κ₁ ^ 4) * (O / (l : ℝ) ^ 6) := by
      dsimp only [C_rem]; ring
    have hrem : 0 ≤ (C₀ / κ₁ ^ 4) * ((l : ℝ) ^ 2 * E) +
        ((C₀ * C_glob + wallTailConst) / κ₁ ^ 4) * (O / (l : ℝ) ^ 6) := by positivity
    linarith
  linarith [hmono, hdec, hmid, hwall, hwall', hcomb]

end NonCloseHoleBound

/-! ### Named weighted close-hole input and exact sufficient strength -/

section ConditionalMarkedTests

/-- **Exact budget-level weighted close-hole input** at a given configuration of parameters:
`∑ x, ϕ(x)² closeHoleWt .d3 (4 * l) x g ≤ η_ch * B`, where
`B = weightedKinetic .d3 R ϕ g + l * weightedWallKinetic .d3 l v R ϕ g + occupation .d3 (thicken .d3 r A) g`.

For the second test of `FixedShift.tests` with accuracy `δ > 0` and prefactor `R² β₁`
(e.g. `R² β₁ = C₂ R` when `β₁ = C₂ / R`), the exact sufficient strength of this input once the
non-close-hole remainder is bounded by `δ_rem * B` (`δ_rem < δ`) is
`η_ch ≤ (δ - δ_rem) / (R² * β₁)` (for instance `η_ch = δ / (2 * R² * β₁) = δ / (2 * C₂ * R)`). -/
def WeightedCloseHoleAt {L : ℕ} [NeZero L] (l : ℕ) (R r : ℝ)
    (v : Sites .d3 L) (A : Region .d3 L) (ϕ : Sites .d3 L → ℝ)
    (g : TJConf (Sites .d3 L) → ℂ) (η_ch : ℝ) : Prop :=
  ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g ≤
    η_ch * (weightedKinetic .d3 R ϕ g +
      (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
      occupation .d3 (thicken .d3 r A) g)

/-- **Quantitative `O(l²)` weighted close-hole estimate** matching the sharp cutoff-weighted
scaling `(1 / R²) weightedKinetic + lip² occupation`:
for `β₁ = C₂ / R`, `l = ⌈R^(9/20)⌉₊`, `q ≥ R`, and `lip = O(1 / q)`, this gives
`η_ch = O(l² / R²) = O(R^(-11/10))`, which multiplied by `R² β₁ = C₂ R` is `O(C₂ R^(-1/10)) → 0`,
strictly stronger than the `δ / (2 * C₂ * R)` budget threshold. -/
def WeightedCloseHoleBound (C_ch : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L] (l : ℕ), 1 ≤ l → 8 * l + 1 ≤ L →
    ∀ (A : Region .d3 L) {r R lip : ℝ},
      ((8 * l : ℕ) : ℝ) ≤ r → 0 < R → 0 ≤ lip →
      ∀ (ϕ : Sites .d3 L → ℝ),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
        ∀ (g : TJConf (Sites .d3 L) → ℂ),
          ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g ≤
            C_ch * (l : ℝ) ^ 2 *
              ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
                lip ^ 2 * occupation .d3 (thicken .d3 r A) g)

/-- `WeightedCloseHoleBound C_ch` implies `WeightedCloseHoleAt` with explicit budget
`η_ch = C_ch * l² * max (1 / R²) (lip²)`. -/
lemma weightedCloseHoleAt_of_bound {C_ch : ℝ} (hch : WeightedCloseHoleBound C_ch)
    (hC_ch : 0 ≤ C_ch)
    {L : ℕ} [NeZero L] (l : ℕ) (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L)
    (v : Sites .d3 L) (A : Region .d3 L) {r R lip : ℝ}
    (hr : ((8 * l : ℕ) : ℝ) ≤ r) (hR : 0 < R) (hlip0 : 0 ≤ lip)
    (ϕ : Sites .d3 L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    WeightedCloseHoleAt l R r v A ϕ g
      (C_ch * (l : ℝ) ^ 2 * max (1 / R ^ 2) (lip ^ 2)) := by
  unfold WeightedCloseHoleAt
  have hb := hch l hl hL A hr hR hlip0 ϕ hsupp hlip g
  have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ g
  have hw_nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
  have h1 : (1 / R ^ 2) * weightedKinetic .d3 R ϕ g ≤
      max (1 / R ^ 2) (lip ^ 2) * weightedKinetic .d3 R ϕ g :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hk_nn
  have h2 : lip ^ 2 * occupation .d3 (thicken .d3 r A) g ≤
      max (1 / R ^ 2) (lip ^ 2) * occupation .d3 (thicken .d3 r A) g :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) ho_nn
  have hmax_nn : 0 ≤ max (1 / R ^ 2) (lip ^ 2) :=
    le_trans (by positivity) (le_max_left _ _)
  have h3 : (1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
      lip ^ 2 * occupation .d3 (thicken .d3 r A) g ≤
      max (1 / R ^ 2) (lip ^ 2) *
        (weightedKinetic .d3 R ϕ g + (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
          occupation .d3 (thicken .d3 r A) g) := by
    nlinarith [mul_nonneg hmax_nn hw_nn]
  refine hb.trans ?_
  calc
    C_ch * (l : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) ≤
      C_ch * (l : ℝ) ^ 2 *
        (max (1 / R ^ 2) (lip ^ 2) *
          (weightedKinetic .d3 R ϕ g + (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
            occupation .d3 (thicken .d3 r A) g)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **Exact sufficient-strength reduction (`marked_test_of_closeHoleAt`):**
Given `WeightedCloseHoleAt l R r v A ϕ g η_ch` with `R² * β₁ * η_ch + δ_rem ≤ δ`, where
`δ_rem` bounds the quantitative non-close-hole prefactors, the second conjunct of
`FixedShift.tests` holds at shift `v`. -/
theorem marked_test_of_closeHoleAt :
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ {L : ℕ} [NeZero L] (b l : ℕ) {κ β₁ δ η_ch r R lip : ℝ},
        5 ≤ l → 360 * l + 10 ≤ L → 0 < κ → 0 ≤ β₁ →
        ((5 * l + 3 : ℕ) : ℝ) ≤ r → 0 < R → 0 ≤ lip →
        ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ),
          (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
          ∀ (A : Region .d3 L),
            (∀ x, ϕ x ≠ 0 → x ∈ A) →
            (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
            ∀ (g : TJConf (Sites .d3 L) → ℂ),
              WeightedCloseHoleAt l R r v A ϕ g η_ch →
              R ^ 2 * β₁ * η_ch +
                max (β₁ * (l : ℝ) ^ 2 * (C_rem / (min κ 1) ^ 4))
                  (R ^ 2 * β₁ * (C_rem / (min κ 1) ^ 4) *
                    ((l : ℝ) ^ 2 * lip ^ 2 + 1 / (l : ℝ) ^ 6)) ≤ δ →
              R ^ 2 * β₁ * sumM b κ l v (family g ϕ) ≤
                δ * (weightedKinetic .d3 R ϕ g +
                  (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
                  occupation .d3 (thicken .d3 r A) g) := by
  obtain ⟨C_rem, hC_rem, hnc⟩ := sumM_nonClose_quantitative
  refine ⟨C_rem, hC_rem, ?_⟩
  intro L _ b l κ β₁ δ η_ch r R lip hl hL hκ hβ₁ hr hR hlip0 v ϕ hϕ A hsupp hlip g hch hbud
  have h1 := hnc b l hl hL hκ hr hR hlip0 v ϕ hϕ A hsupp hlip g
  let K := weightedKinetic .d3 R ϕ g
  let W := (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g
  let O := occupation .d3 (thicken .d3 r A) g
  let B := K + W + O
  have hK : 0 ≤ K := weightedKinetic_nonneg (d := .d3) R ϕ g
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have hO : 0 ≤ O := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let cK := β₁ * (l : ℝ) ^ 2 * (C_rem / (min κ 1) ^ 4)
  let cO := R ^ 2 * β₁ * (C_rem / (min κ 1) ^ 4) * ((l : ℝ) ^ 2 * lip ^ 2 + 1 / (l : ℝ) ^ 6)
  let M_rem := max cK cO
  have hM_nn : 0 ≤ M_rem := by
    refine le_trans ?_ (le_max_left cK cO)
    have hκ₁ : 0 < min κ 1 := lt_min hκ zero_lt_one
    dsimp only [cK]
    positivity
  have hR2 : R ^ 2 * (1 / R ^ 2) = 1 := mul_one_div_cancel (pow_ne_zero 2 hR.ne')
  have hrem_eq :
      R ^ 2 * β₁ * ((C_rem / (min κ 1) ^ 4) *
        ((l : ℝ) ^ 2 * ((1 / R ^ 2) * K + lip ^ 2 * O) + O / (l : ℝ) ^ 6)) =
      cK * K + cO * O := by
    dsimp only [cK, cO]
    have hdiv : O / (l : ℝ) ^ 6 = (1 / (l : ℝ) ^ 6) * O := by ring
    rw [hdiv]
    linear_combination (β₁ * (C_rem / (min κ 1) ^ 4) * (l : ℝ) ^ 2 * K) * hR2
  have hrem_le : cK * K + cO * O ≤ M_rem * B := by
    have hk_le : cK * K ≤ M_rem * K := mul_le_mul_of_nonneg_right (le_max_left cK cO) hK
    have ho_le : cO * O ≤ M_rem * O := mul_le_mul_of_nonneg_right (le_max_right cK cO) hO
    have hw_le : 0 ≤ M_rem * W := mul_nonneg hM_nn hW
    dsimp only [B] at hk_le ho_le hw_le ⊢
    linarith
  have hch' : ∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g ≤ η_ch * B := hch
  have htot : R ^ 2 * β₁ * sumM b κ l v (family g ϕ) ≤
      (R ^ 2 * β₁ * η_ch + M_rem) * B := by
    have hstep2 :
        R ^ 2 * β₁ *
          ((∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g) +
            (C_rem / (min κ 1) ^ 4) *
              ((l : ℝ) ^ 2 * ((1 / R ^ 2) * K + lip ^ 2 * O) + O / (l : ℝ) ^ 6)) ≤
        R ^ 2 * β₁ * (η_ch * B) + M_rem * B := by
      rw [mul_add, hrem_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hch' (by positivity)) hrem_le
    have h1' : R ^ 2 * β₁ * sumM b κ l v (family g ϕ) ≤
        R ^ 2 * β₁ *
          ((∑ x : Sites .d3 L, ϕ x ^ 2 * Crude.closeHoleWt .d3 (4 * l) x g) +
            (C_rem / (min κ 1) ^ 4) *
              ((l : ℝ) ^ 2 * ((1 / R ^ 2) * K + lip ^ 2 * O) + O / (l : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show R ^ 2 * β₁ * (η_ch * B) + M_rem * B = (R ^ 2 * β₁ * η_ch + M_rem) * B by ring]
  exact htot.trans (mul_le_mul_of_nonneg_right hbud hB)

/-- **Quantitative marked-sites bound (`marked_test_quantitative_of_closeHole`):**
Assuming `WeightedCloseHoleBound C_ch`, `R² * β₁ * sumM b κ l v (family g ϕ)` is bounded at
**every** shift `v` and for **arbitrary** `0 < κ` and `b : ℕ` with explicit quantitative kinetic
and occupation prefactors. -/
theorem marked_test_quantitative_of_closeHole :
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ {C_ch : ℝ}, WeightedCloseHoleBound C_ch →
        ∀ {L : ℕ} [NeZero L] (b l : ℕ) {κ β₁ r R lip : ℝ},
          5 ≤ l → 360 * l + 10 ≤ L → 0 < κ → 0 ≤ β₁ →
          ((8 * l : ℕ) : ℝ) ≤ r → 0 < R → 0 ≤ lip →
          ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ),
            (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
            ∀ (A : Region .d3 L),
              (∀ x, ϕ x ≠ 0 → x ∈ A) →
              (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
              ∀ (g : TJConf (Sites .d3 L) → ℂ),
                R ^ 2 * β₁ * sumM b κ l v (family g ϕ) ≤
                  (β₁ * (l : ℝ) ^ 2 * (C_ch + C_rem / (min κ 1) ^ 4)) *
                    weightedKinetic .d3 R ϕ g +
                  (R ^ 2 * β₁ *
                    ((l : ℝ) ^ 2 * lip ^ 2 * (C_ch + C_rem / (min κ 1) ^ 4) +
                      (C_rem / (min κ 1) ^ 4) / (l : ℝ) ^ 6)) *
                    occupation .d3 (thicken .d3 r A) g := by
  obtain ⟨C_rem, hC_rem, hnc⟩ := sumM_nonClose_quantitative
  refine ⟨C_rem, hC_rem, ?_⟩
  intro C_ch hch L _ b l κ β₁ r R lip hl hL hκ hβ₁ hr hR hlip0 v ϕ hϕ A hsupp hlip g
  have hr5 : ((5 * l + 3 : ℕ) : ℝ) ≤ r :=
    le_trans (by exact_mod_cast (show 5 * l + 3 ≤ 8 * l by omega)) hr
  have h1 := hnc b l hl hL hκ hr5 hR hlip0 v ϕ hϕ A hsupp hlip g
  have h2 := hch l (by omega) (by omega) A hr hR hlip0 ϕ hsupp hlip g
  have hsum : sumM b κ l v (family g ϕ) ≤
      C_ch * (l : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) +
      (C_rem / (min κ 1) ^ 4) *
        ((l : ℝ) ^ 2 *
          ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
            lip ^ 2 * occupation .d3 (thicken .d3 r A) g) +
         occupation .d3 (thicken .d3 r A) g / (l : ℝ) ^ 6) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ R ^ 2 * β₁ by positivity)
  have hR2 : R ^ 2 * (1 / R ^ 2) = 1 := mul_one_div_cancel (pow_ne_zero 2 hR.ne')
  refine hmul.trans (le_of_eq ?_)
  let K := weightedKinetic .d3 R ϕ g
  let O := occupation .d3 (thicken .d3 r A) g
  let D := C_rem / (min κ 1) ^ 4
  change R ^ 2 * β₁ *
      (C_ch * (l : ℝ) ^ 2 * ((1 / R ^ 2) * K + lip ^ 2 * O) +
        D * ((l : ℝ) ^ 2 * ((1 / R ^ 2) * K + lip ^ 2 * O) + O / (l : ℝ) ^ 6)) =
    (β₁ * (l : ℝ) ^ 2 * (C_ch + D)) * K +
    (R ^ 2 * β₁ * ((l : ℝ) ^ 2 * lip ^ 2 * (C_ch + D) + D / (l : ℝ) ^ 6)) * O
  have hdiv1 : O / (l : ℝ) ^ 6 = (1 / (l : ℝ) ^ 6) * O := by ring
  have hdiv2 : D / (l : ℝ) ^ 6 = D * (1 / (l : ℝ) ^ 6) := by ring
  rw [hdiv1, hdiv2]
  linear_combination (β₁ * (l : ℝ) ^ 2 * (C_ch + D) * K) * hR2

/-! ### Specialization to `β₁ = C₂ / R`, `l = ⌈R^(9/20)⌉₊`, `q ≥ R`, and large `L` -/

/-- `Exterior.side R` (`⌈(R^(1/20))^9⌉₊`) is identically `⌈R^(9/20)⌉₊` for `0 ≤ R`. -/
lemma side_eq_ceil_rpow {R : ℝ} (hR : 0 ≤ R) :
    Exterior.side R = ⌈R ^ (9 / 20 : ℝ)⌉₊ := by
  unfold Exterior.side Exterior.root
  rw [← Real.rpow_mul_natCast hR]
  norm_num

/-- `8 * l ≤ loopLen 3 (2 * l)` (`8 * l ≤ 16 * l + 12`), so `r = loopLen 3 (2 * l)` satisfies
both the loop-box radius condition `5 * l + 3 ≤ r` and the close-hole radius condition
`8 * l ≤ r`. -/
lemma eight_mul_le_loopLen (l : ℕ) :
    ((8 * l : ℕ) : ℝ) ≤ (Plaquette.loopLen 3 (2 * l) : ℝ) := by
  have hnat : 8 * l ≤ Plaquette.loopLen 3 (2 * l) := by
    unfold Plaquette.loopLen; omega
  exact_mod_cast hnat

/-- The exact second test (marked sites) of `WeakExchange.FixedShift.tests` in `FixedTests.lean`,
quantified universally over every shift `v`, cutoff `ϕ ∈ [0, 1]` supported on `A` with
nearest-neighbor Lipschitz constant `lip`, and wave `g`. -/
def MarkedTest (L l b : ℕ) [NeZero L] (R κ δ β₁ r lip : ℝ) : Prop :=
  ∀ (v : Sites .d3 L) (ϕ : Sites .d3 L → ℝ), (∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (A : Region .d3 L), (∀ x, ϕ x ≠ 0 → x ∈ A) →
      (∀ x y : Sites .d3 L, (torusGraph 3 L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    ∀ (g : TJConf (Sites .d3 L) → ℂ),
      let G := family g ϕ
      let B := weightedKinetic .d3 R ϕ g + (l : ℝ) * weightedWallKinetic .d3 l v R ϕ g +
        occupation .d3 (thicken .d3 r A) g
      R ^ 2 * β₁ * sumM b κ l v G ≤ δ * B

/-- `WeakExchange.FixedShift.tests` projects directly to `MarkedTest` as its second conjunct. -/
lemma markedTest_of_tests {L l b : ℕ} [NeZero L] {R κ δ w β₁ r lip : ℝ}
    (h : FixedShift.tests L l b R κ δ w β₁ r lip) :
    MarkedTest L l b R κ δ β₁ r lip :=
  fun v ϕ hϕ A hsupp hlip g => (h v ϕ hϕ A hsupp hlip g).2.1

/-- Explicit quantitative `R`-threshold version of the second test of `FixedShift.tests`
at **every** shift `v`, for arbitrary fixed `0 < κ`, `b : ℕ`, `0 < C₂`, `0 ≤ C_lip`, `0 < δ`,
`β₁ = C₂ / R`, `l = Exterior.side R` (`= ⌈R^(9/20)⌉₊`), `q ≥ R`, and `360 * l + 10 ≤ L`. -/
theorem marked_test_side_threshold_of_closeHole :
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ {C_ch : ℝ}, 0 ≤ C_ch → WeightedCloseHoleBound C_ch →
        ∀ {κ C₂ C_lip δ : ℝ} (b : ℕ),
          0 < κ → 0 < C₂ → 0 ≤ C_lip → 0 < δ →
          let K_tot := C_ch + C_rem / (min κ 1) ^ 4
          let t₀ := max 2 ((4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * (C_rem / (min κ 1) ^ 4)) / δ)
          ∀ {R : ℝ}, 0 < R → t₀ ≤ Exterior.root R →
            ∀ {q : ℕ}, R ≤ (q : ℝ) →
              ∀ {L : ℕ} [NeZero L], 360 * Exterior.side R + 10 ≤ L →
                ∀ {r lip : ℝ},
                  ((8 * Exterior.side R : ℕ) : ℝ) ≤ r →
                  0 ≤ lip → lip ≤ C_lip / (q : ℝ) →
                  MarkedTest L (Exterior.side R) b R κ δ (C₂ / R) r lip := by
  obtain ⟨C_rem, hC_rem, hquant⟩ := marked_test_quantitative_of_closeHole
  refine ⟨C_rem, hC_rem, ?_⟩
  intro C_ch hC_ch hch κ C₂ C_lip δ b hκ hC₂ hC_lip hδ K_tot t₀ R hR_pos ht₀ q hq L _ hL
    r lip hr hlip0 hlip_q v ϕ hϕ A hsupp hlip g
  dsimp only
  let t := Exterior.root R
  let l := Exterior.side R
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht₀
  have ht1 : 1 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hRt : t ^ 20 = R := Exterior.root_pow hR_pos.le
  have hl_bds : t ^ 9 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 2 * t ^ 9 := Exterior.ceil_bounds ht1 9
  have hl5 : 5 ≤ l := by
    have h29 : (5 : ℝ) ≤ t ^ 9 := by
      have : (2 : ℝ) ^ 9 ≤ t ^ 9 := pow_le_pow_left₀ (by norm_num) ht2 9
      linarith [show (5 : ℝ) ≤ (2 : ℝ) ^ 9 by norm_num]
    have h5r : (5 : ℝ) ≤ (l : ℝ) := h29.trans hl_bds.1
    exact_mod_cast h5r
  have hβ₁_nn : 0 ≤ C₂ / R := div_nonneg hC₂.le hR_pos.le
  have hmain := hquant hch b l hl5 hL hκ hβ₁_nn hr hR_pos hlip0 v ϕ hϕ A hsupp hlip g
  have hκ₁ : 0 < min κ 1 := lt_min hκ zero_lt_one
  let D := C_rem / (min κ 1) ^ 4
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot]; linarith
  -- Bound `(C₂ / R) * l² ≤ 4 * C₂ / t`
  have h_l2_R : (C₂ / R) * (l : ℝ) ^ 2 ≤ 4 * C₂ / t := by
    have h1 : (l : ℝ) ^ 2 ≤ (2 * t ^ 9) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg l) hl_bds.2 2
    calc
      (C₂ / R) * (l : ℝ) ^ 2 ≤ (C₂ / R) * (2 * t ^ 9) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hβ₁_nn
      _ = (4 * C₂ * t ^ 18) / t ^ 20 := by rw [← hRt]; ring
      _ ≤ 4 * C₂ / t := by
        rw [div_le_div_iff₀ (pow_pos ht_pos 20) ht_pos]
        have hpow : t ^ 19 ≤ t ^ 20 := Exterior.power_drop ht1 (by decide : 19 ≤ 20)
        nlinarith
  -- Bound `R * lip ≤ C_lip`
  have hq_pos : 0 < (q : ℝ) := hR_pos.trans_le hq
  have hR_lip : R * lip ≤ C_lip := by
    calc
      R * lip ≤ (q : ℝ) * (C_lip / (q : ℝ)) :=
        mul_le_mul hq hlip_q hlip0 (Nat.cast_nonneg q)
      _ = C_lip := mul_div_cancel₀ C_lip hq_pos.ne'
  have hR2_lip2 : R ^ 2 * lip ^ 2 ≤ C_lip ^ 2 := by
    calc
      R ^ 2 * lip ^ 2 = (R * lip) ^ 2 := by ring
      _ ≤ C_lip ^ 2 := pow_le_pow_left₀ (by positivity) hR_lip 2
  -- Bound `R² * (C₂ / R) / l⁶ ≤ C₂ / t`
  have h_R_l6 : R ^ 2 * (C₂ / R) * (D / (l : ℝ) ^ 6) ≤ C₂ * D / t := by
    have hl_pos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have ht9_le : (t ^ 9) ^ 6 ≤ (l : ℝ) ^ 6 :=
      pow_le_pow_left₀ (pow_nonneg ht_pos.le 9) hl_bds.1 6
    have hR_cancel : R ^ 2 * (C₂ / R) = C₂ * R := by
      field_simp [hR_pos.ne']
    rw [hR_cancel]
    calc
      (C₂ * R) * (D / (l : ℝ) ^ 6) = (C₂ * D * R) / (l : ℝ) ^ 6 := by ring
      _ ≤ (C₂ * D * R) / (t ^ 9) ^ 6 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ht9_le
      _ = (C₂ * D * t ^ 20) / t ^ 54 := by rw [← hRt]; ring
      _ ≤ C₂ * D / t := by
        rw [div_le_div_iff₀ (pow_pos ht_pos 54) ht_pos]
        have hpow : t ^ 21 ≤ t ^ 54 := Exterior.power_drop ht1 (by decide : 21 ≤ 54)
        have hmul_pow := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C₂ * D by positivity)
        linarith [show C₂ * D * t ^ 20 * t = C₂ * D * t ^ 21 by ring]
  -- Kinetic prefactor ≤ δ
  have hbud_t : (4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * D) / t ≤ δ := by
    have ht_ge : (4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * D) / δ ≤ t :=
      le_trans (le_max_right _ _) ht₀
    rw [div_le_iff₀ ht_pos]
    have hm := (div_le_iff₀ hδ).mp ht_ge
    linarith
  have hcoef_K : (C₂ / R) * (l : ℝ) ^ 2 * K_tot ≤ δ := by
    calc
      (C₂ / R) * (l : ℝ) ^ 2 * K_tot ≤ (4 * C₂ / t) * K_tot :=
        mul_le_mul_of_nonneg_right h_l2_R hK_tot_pos.le
      _ ≤ (4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * D) / t := by
        have hnum : 4 * C₂ * K_tot ≤ 4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * D := by
          nlinarith [mul_nonneg (show 0 ≤ 4 * C₂ * K_tot by positivity) (sq_nonneg C_lip)]
        calc
          (4 * C₂ / t) * K_tot = (4 * C₂ * K_tot) / t := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hnum ht_pos.le
      _ ≤ δ := hbud_t
  -- Occupation prefactor ≤ δ
  have hcoef_O : R ^ 2 * (C₂ / R) * ((l : ℝ) ^ 2 * lip ^ 2 * K_tot + D / (l : ℝ) ^ 6) ≤ δ := by
    have hterm1 : R ^ 2 * (C₂ / R) * ((l : ℝ) ^ 2 * lip ^ 2 * K_tot) ≤
        (4 * C₂ * C_lip ^ 2 * K_tot) / t := by
      have hrew : R ^ 2 * (C₂ / R) * ((l : ℝ) ^ 2 * lip ^ 2 * K_tot) =
          ((C₂ / R) * (l : ℝ) ^ 2) * (R ^ 2 * lip ^ 2) * K_tot := by ring
      rw [hrew]
      have hm12 : ((C₂ / R) * (l : ℝ) ^ 2) * (R ^ 2 * lip ^ 2) ≤ (4 * C₂ / t) * C_lip ^ 2 :=
        mul_le_mul h_l2_R hR2_lip2 (by positivity) (by positivity)
      calc
        ((C₂ / R) * (l : ℝ) ^ 2) * (R ^ 2 * lip ^ 2) * K_tot ≤
            ((4 * C₂ / t) * C_lip ^ 2) * K_tot :=
          mul_le_mul_of_nonneg_right hm12 hK_tot_pos.le
        _ = (4 * C₂ * C_lip ^ 2 * K_tot) / t := by ring
    calc
      R ^ 2 * (C₂ / R) * ((l : ℝ) ^ 2 * lip ^ 2 * K_tot + D / (l : ℝ) ^ 6) =
          R ^ 2 * (C₂ / R) * ((l : ℝ) ^ 2 * lip ^ 2 * K_tot) +
            R ^ 2 * (C₂ / R) * (D / (l : ℝ) ^ 6) := by ring
      _ ≤ (4 * C₂ * C_lip ^ 2 * K_tot) / t + (C₂ * D) / t := add_le_add hterm1 h_R_l6
      _ ≤ (4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * D) / t := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ ht_pos.le
        linarith [show 0 ≤ 4 * C₂ * K_tot by positivity]
      _ ≤ δ := hbud_t
  have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ g
  have hw_nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (weightedWallKinetic_nonneg (d := .d3) l v R ϕ g)
  have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
  have hK_le := mul_le_mul_of_nonneg_right hcoef_K hk_nn
  have hO_le := mul_le_mul_of_nonneg_right hcoef_O ho_nn
  have hW_nn : 0 ≤ δ * ((l : ℝ) * weightedWallKinetic .d3 l v R ϕ g) :=
    mul_nonneg hδ.le hw_nn
  dsimp only [K_tot, D, l] at hmain hK_le hO_le hW_nn ⊢
  linarith

/-- **Asymptotic specialization (`marked_test_side_of_closeHole`):**
Given `WeightedCloseHoleBound C_ch`, for arbitrary fixed positive `κ`, `b : ℕ`, `0 < C₂`,
`0 ≤ C_lip` (in particular `C_lip = 1800 + 4` as in `Exterior.fixed`), and `0 < δ`,
for `∀ᶠ R in atTop`, setting `β₁ = C₂ / R` and `l = Exterior.side R = ⌈R^(9/20)⌉₊`, for all
`q ≥ R` and `∀ᶠ L in atTop`, the second test of `FixedShift.tests` holds at **every** shift `v`
(including at `r = (loopLen 3 (2 * l) : ℝ)` and `lip = (1800 + 4) / (q : ℝ)`). -/
theorem marked_test_side_of_closeHole
    {C_ch : ℝ} (hC_ch : 0 ≤ C_ch) (hch : WeightedCloseHoleBound C_ch)
    {κ C₂ C_lip δ : ℝ} (b : ℕ)
    (hκ : 0 < κ) (hC₂ : 0 < C₂) (hC_lip : 0 ≤ C_lip) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop,
      ∀ q : ℕ, R ≤ (q : ℝ) →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          ∀ {r lip : ℝ},
            ((8 * Exterior.side R : ℕ) : ℝ) ≤ r →
            0 ≤ lip → lip ≤ C_lip / (q : ℝ) →
            MarkedTest L (Exterior.side R) b R κ δ (C₂ / R) r lip := by
  obtain ⟨C_rem, _, hthresh⟩ := marked_test_side_threshold_of_closeHole
  let K_tot := C_ch + C_rem / (min κ 1) ^ 4
  let t₀ := max 2 ((4 * C₂ * (1 + C_lip ^ 2) * K_tot + C₂ * (C_rem / (min κ 1) ^ 4)) / δ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Exterior.root_grows.eventually (eventually_ge_atTop t₀)] with R hR_pos ht₀
  intro q hq
  filter_upwards [eventually_ge_atTop (360 * Exterior.side R + 10)] with L hL _
    r lip hr hlip0 hlip_q
  exact hthresh hC_ch hch b hκ hC₂ hC_lip hδ hR_pos ht₀ hq hL hr hlip0 hlip_q

end ConditionalMarkedTests

end WeakExchange.FixedMarks
