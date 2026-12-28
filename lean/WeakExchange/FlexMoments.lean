-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexRaw
public import WeakExchange.OutsideCells
import all WeakExchange.OutsideCells
import Mathlib

/-! # Integrals of truncated and untruncated energies for rectangular measurements -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside

variable [Mesh]

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable {L l : ℕ} [NeZero L]
section
variable {d : Dim}
lemma measurable_weighted_rawDensityMatrix (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (a b : Orb d L) :
    Measurable (fun ω : Sites d L → Label (Sites d L) =>
      ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) * rawDensityMatrix d L l v φ ω a b) := by
  have heq : ∀ ω, ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) * rawDensityMatrix d L l v φ ω a b =
      ∑ Y : Finset (Sites d L),
        (labelSpinor d L l v ω a.1 a.2 *
          amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y a.1) *
        star (labelSpinor d L l v ω b.1 b.2 *
          amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y b.1) := by
    intro ω
    by_cases hW : spinLabelWeight d L l v φ ω = 0
    · rw [hW, Complex.ofReal_zero, zero_mul]
      have hX0 : ∀ X, labelAmp d L l v φ ω X = 0 := fun X => by
        have hsq : ‖labelAmp d L l v φ ω X‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hW X (Finset.mem_univ X)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      refine (Finset.sum_eq_zero fun Y _ => ?_).symm
      unfold amp
      split_ifs <;> simp [hX0]
    · have hW_pos : 0 < spinLabelWeight d L l v φ ω :=
        lt_of_le_of_ne (spinLabelWeight_nonneg v φ ω) (Ne.symm hW)
      simp only [rawDensityMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      unfold normOneHoleAmp
      rw [ite_eq_right hW,ite_eq_right hW]
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
      have hcancel : ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) *
          ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) *
          ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [mul_assoc, one_div, ← mul_inv, Real.mul_self_sqrt hW_pos.le,
          mul_inv_cancel₀ hW_pos.ne']
      linear_combination
        (labelSpinor d L l v ω a.1 a.2 *
          amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y a.1) *
        (conj (labelSpinor d L l v ω b.1 b.2) *
          conj (amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y b.1)) * hcancel
  simp_rw [heq]
  have hamp_meas : ∀ Y x, Measurable (fun ω : Sites d L → Label (Sites d L) =>
      amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x) := by
    intro Y x
    unfold amp
    by_cases hx : x ∈ Y
    · simp only [ite_eq_left hx]; exact measurable_const
    · simp only [ite_eq_right hx, smul_eq_mul]
      exact measurable_const.mul (measurable_labelAmp_bounded v φ (insert x Y)).1
  refine Finset.measurable_sum _ fun Y _ => ?_
  refine ((measurable_labelSpinor v a.1 a.2).mul (hamp_meas Y a.1)).mul ?_
  exact Complex.continuous_conj.measurable.comp
    ((measurable_labelSpinor v b.1 b.2).mul (hamp_meas Y b.1))

lemma measurable_rawDensityMatrix (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (a b : Orb d L) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => rawDensityMatrix d L l v φ ω a b) := by
  let G : (Sites d L → Label (Sites d L)) → ℂ := fun ω =>
    ((spinLabelWeight d L l v φ ω : ℝ) : ℂ) * rawDensityMatrix d L l v φ ω a b
  have hGm : Measurable G := measurable_weighted_rawDensityMatrix v φ a b
  have heq : (fun ω => rawDensityMatrix d L l v φ ω a b) =
      fun ω => if spinLabelWeight d L l v φ ω = 0 then 0
        else (((spinLabelWeight d L l v φ ω)⁻¹ : ℝ) : ℂ) * G ω := by
    funext ω
    by_cases hW : spinLabelWeight d L l v φ ω = 0
    · simp [rawDensityMatrix, normOneHoleAmp, hW]
    · dsimp only [G]
      rw [ite_eq_right hW, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hW, Complex.ofReal_one, one_mul]
  rw [heq]
  refine Measurable.ite
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_spinLabelWeight v φ))
    measurable_const ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_spinLabelWeight v φ).inv).mul hGm

end

private lemma measurable_pair_family_3d
    (p : (Sites .d3 L → Label (Sites .d3 L)) → Pair .d3 L)
    (Ω₀ : Region .d3 L) (hΩ : ∀ ω, (p ω).Ω = Ω₀)
    (v : Sites .d3 L) (hχ : ∀ ω, (p ω).χ = labelSpinor .d3 L l v ω)
    (hΓ : ∀ a b : Orb .d3 L, Measurable fun ω => (p ω).Γ a b)
    (W : Window) (R μ : ℝ) (Y : Region .d3 L) :
    Measurable (fun ω => (p ω).localTrace Y) ∧
    Measurable (fun ω => (p ω).q W R Y) ∧
    Measurable (fun ω => (p ω).qbar W R Y) ∧
    Measurable (fun ω => (p ω).excess W R μ Y) := by
  have hre : ∀ a b : Orb .d3 L, Measurable fun ω => ((p ω).Γ a b).re := fun a b =>
    Complex.continuous_re.measurable.comp (hΓ a b)
  have htr : Measurable fun ω => (p ω).localTrace Y := by
    unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => hre (x, i) (x, i)
  have hline_meas : ∀ (z : Sites .d3 L) (i j : Fin 2),
      Measurable fun ω => (p ω).line z i j := by
    intro z i j
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have heq : (fun ω => (p ω).line z i j) =
        fun ω => if z ∈ Ω₀ then rankOneProj (labelSpinor .d3 L l v ω z) i j else 0 := by
      funext ω
      by_cases hz : z ∈ Ω₀ <;> simp [Pair.line, hd, Pair.siteP, hΩ ω, hχ ω, hz]
    rw [heq]
    by_cases hz : z ∈ Ω₀
    · simp only [hz, ↓reduceIte, rankOneProj, Matrix.of_apply, RCLike.star_def]
      exact (measurable_labelSpinor v z i).mul
        (Complex.continuous_conj.measurable.comp (measurable_labelSpinor v z j))
    · simp only [hz, ↓reduceIte]; exact measurable_const
  have hmulVec_meas : ∀ (M : (Sites .d3 L → Label (Sites .d3 L)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, Measurable fun ω => M ω i j) →
      ∀ x y : Sites .d3 L,
        Measurable fun ω => ∑ k : Orb .d3 L, sq2 (M ω *ᵥ (p ω).deltaColumn x y k) := by
    intro M hM x y
    have heq : (fun ω => ∑ k : Orb .d3 L, sq2 (M ω *ᵥ (p ω).deltaColumn x y k)) =
        fun ω => ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          M ω i j₁ * star (M ω i j₂) *
            ((p ω).Γ (y, j₁) (y, j₂) - (p ω).Γ (y, j₁) (x, j₂) -
             (p ω).Γ (x, j₁) (y, j₂) + (p ω).Γ (x, j₁) (x, j₂))).re := by
      funext ω; exact sum_sq2_mulVec_deltaColumn (p ω) (M ω) x y
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun j₁ _ => Finset.measurable_sum _ fun j₂ _ => ?_
    refine ((hM i j₁).mul (Complex.continuous_conj.measurable.comp (hM i j₂))).mul ?_
    exact (((hΓ (y, j₁) (y, j₂)).sub (hΓ (y, j₁) (x, j₂))).sub (hΓ (x, j₁) (y, j₂))).add
      (hΓ (x, j₁) (x, j₂))
  have hsq2_meas : ∀ x y : Sites .d3 L,
      Measurable fun ω => ∑ k : Orb .d3 L, sq2 ((p ω).deltaColumn x y k) := by
    intro x y
    simpa using hmulVec_meas (fun _ => 1) (fun _ _ => measurable_const) x y
  have hbf_meas : ∀ x y : Sites .d3 L,
      Measurable fun ω => ∑ k : Orb .d3 L,
        (p ω).bondForm W x y ((p ω).deltaColumn x y k) := by
    intro x y
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have heq : (fun ω => ∑ k : Orb .d3 L, (p ω).bondForm W x y ((p ω).deltaColumn x y k)) =
        fun ω => W.α * (∑ k, sq2 ((p ω).deltaColumn x y k)) +
          (1 - W.α) / 2 *
            ((∑ k, sq2 ((p ω).line x *ᵥ (p ω).deltaColumn x y k)) +
             (∑ k, sq2 ((p ω).line y *ᵥ (p ω).deltaColumn x y k))) := by
      funext ω
      simp only [Pair.bondForm, hd, false_and, ↓reduceIte, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [heq]
    exact (measurable_const.mul (hsq2_meas x y)).add
      (measurable_const.mul ((hmulVec_meas (fun ω => (p ω).line x) (hline_meas x) x y).add
        (hmulVec_meas (fun ω => (p ω).line y) (hline_meas y) x y)))
  have hq : Measurable fun ω => (p ω).q W R Y := by
    unfold Pair.q HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hsq2_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hqbar : Measurable fun ω => (p ω).qbar W R Y := by
    unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hbf_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hexcess : Measurable fun ω => (p ω).excess W R μ Y := by
    have heq : (fun ω => (p ω).excess W R μ Y) =
        fun ω => (p ω).qbar W R Y - R ^ 2 * μ * (p ω).localTrace Y +
          exchangeDensity Dim.d3.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d3.toNat := by
      funext ω; simp [Pair.excess, hΩ ω]
    rw [heq]
    exact (hqbar.sub (measurable_const.mul htr)).add measurable_const
  exact ⟨htr, hq, hqbar, hexcess⟩

private lemma integrable_weighted_bounded (v : Sites .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ)
    {Φ : (Sites .d3 L → Label (Sites .d3 L)) → ℝ}
    (hmeas : Measurable Φ) {M : ℝ} (_hM : 0 ≤ M) (hbd : ∀ ω, |Φ ω| ≤ M) :
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * Φ ω)
      (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
  refine (((integral_spinLabelWeight (d := .d3) (L := L) (l := l) v φ).1).mul_const M).mono'
    ((measurable_spinLabelWeight v φ).mul hmeas).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg v φ ω)]
  exact mul_le_mul_of_nonneg_left (hbd ω) (spinLabelWeight_nonneg v φ ω)

/-- Integrability of `spinLabelWeight * localTrace`, `q`, `qbar`, and `excess` on `allMeasure`
for `scalePair (rawPair .d3 L l v φ ω) u hu`. -/
lemma integrable_spinLabelWeight_scalePair_rawPair (v : Sites .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d3 L) :
    let p := fun ω => scalePair (rawPair .d3 L l v φ ω) u hu
    let m := allMeasure (Sites .d3 L) (Sites .d3 L)
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
  intro p m
  have hm := measurable_pair_family_3d (l := l) p Finset.univ
    (fun ω => by simp [p]) v (fun ω => by simp [p])
    (fun a b => by
      have heq : (fun ω => (p ω).Γ a b) =
          fun ω => (u a.1 : ℂ) * rawDensityMatrix .d3 L l v φ ω a b * (u b.1 : ℂ) := by
        funext ω; simp [p, scalePair_Γ_apply, rawPair_Γ]
      rw [heq]
      exact (measurable_const.mul (measurable_rawDensityMatrix v φ a b)).mul measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m :=
    integrable_weighted_bounded v φ hm.1 (Nat.cast_nonneg Y.card) fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le (p ω) Y).1]
      exact (pair_localTrace_nonneg_le (p ω) Y).2
  have hq_M : 0 ≤ 4 * Dim.d3.toReal * R ^ 2 * (Y.card : ℝ) := by
    have := Sec1.dim_toReal_pos Dim.d3; positivity
  have hq_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m :=
    integrable_weighted_bounded v φ hm.2.1 hq_M fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le (p ω) W R Y).1]
      exact (pair_q_nonneg_le (p ω) W R Y).2
  have hqb_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m :=
    integrable_weighted_bounded v φ hm.2.2.1 hq_M fun ω => by
      have h0 : 0 ≤ (p ω).qbar W R Y :=
        (mul_nonneg W.elliptic.le (pair_q_nonneg_le (p ω) W R Y).1).trans
          ((p ω).qbar_bounds W R Y).1
      rw [abs_of_nonneg h0]
      exact ((p ω).qbar_bounds W R Y).2.trans (pair_q_nonneg_le (p ω) W R Y).2
  have hex_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
    have heq : (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) =
        fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y -
          (R ^ 2 * μ) * (spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) +
          (exchangeDensity Dim.d3.toNat * ((Finset.univ ∩ Y).card : ℝ) / R ^ Dim.d3.toNat) *
            spinLabelWeight .d3 L l v φ ω := by
      funext ω; unfold Pair.excess; simp [p]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_spinLabelWeight (d := .d3) (L := L) (l := l) v φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

/-- Integrability of `spinLabelWeight * localTrace`, `q`, `qbar`, and `excess` on `allMeasure`
for `scalePair (truncPair .d3 L l v Ω φ ω) u hu`. -/
lemma integrable_spinLabelWeight_scalePair_truncPair (v : Sites .d3 L) (Ω : Region .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d3 L) :
    let p := fun ω => scalePair (truncPair .d3 L l v Ω φ ω) u hu
    let m := allMeasure (Sites .d3 L) (Sites .d3 L)
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
  intro p m
  have hm := measurable_pair_family_3d (l := l) p Ω
    (fun ω => by simp [p]) v (fun ω => by simp [p])
    (fun a b => by
      have heq : (fun ω => (p ω).Γ a b) =
          fun ω => if a.1 ∈ Ω ∧ b.1 ∈ Ω then
            (u a.1 : ℂ) * rawDensityMatrix .d3 L l v φ ω a b * (u b.1 : ℂ) else 0 := by
        funext ω
        simp only [p, scalePair_Γ_apply, truncPair_Γ_apply]
        split_ifs <;> ring
      rw [heq]
      by_cases hab : a.1 ∈ Ω ∧ b.1 ∈ Ω
      · simp only [hab, and_self, ↓reduceIte]
        exact (measurable_const.mul (measurable_rawDensityMatrix v φ a b)).mul measurable_const
      · simp only [hab, ↓reduceIte]; exact measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m :=
    integrable_weighted_bounded v φ hm.1 (Nat.cast_nonneg Y.card) fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le (p ω) Y).1]
      exact (pair_localTrace_nonneg_le (p ω) Y).2
  have hq_M : 0 ≤ 4 * Dim.d3.toReal * R ^ 2 * (Y.card : ℝ) := by
    have := Sec1.dim_toReal_pos Dim.d3; positivity
  have hq_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m :=
    integrable_weighted_bounded v φ hm.2.1 hq_M fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le (p ω) W R Y).1]
      exact (pair_q_nonneg_le (p ω) W R Y).2
  have hqb_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m :=
    integrable_weighted_bounded v φ hm.2.2.1 hq_M fun ω => by
      have h0 : 0 ≤ (p ω).qbar W R Y :=
        (mul_nonneg W.elliptic.le (pair_q_nonneg_le (p ω) W R Y).1).trans
          ((p ω).qbar_bounds W R Y).1
      rw [abs_of_nonneg h0]
      exact ((p ω).qbar_bounds W R Y).2.trans (pair_q_nonneg_le (p ω) W R Y).2
  have hex_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
    have heq : (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) =
        fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y -
          (R ^ 2 * μ) * (spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) +
          (exchangeDensity Dim.d3.toNat * ((Ω ∩ Y).card : ℝ) / R ^ Dim.d3.toNat) *
            spinLabelWeight .d3 L l v φ ω := by
      funext ω; unfold Pair.excess; simp [p]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_spinLabelWeight (d := .d3) (L := L) (l := l) v φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

end WeakExchange.Flex
