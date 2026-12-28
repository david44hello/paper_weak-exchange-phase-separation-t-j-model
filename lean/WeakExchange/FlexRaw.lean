-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexMesh
public import WeakExchange.OutsideLabels
import all WeakExchange.OutsideLabels
import Mathlib

/-! # Spin amplitudes, conditional pairs and hole support for a rectangular mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside

variable [Mesh]

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

section SpinLabels

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- Complex-conjugated cell spinor `χ_σ(x) = conj(dirVec(ω(cellIdx l v x).1))`. -/
def labelSpinor (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (ω : Sites d L → Label (Sites d L)) (x : Sites d L) : Spinor :=
  fun i => conj (dirVec (ω (cellIdx l v x)).1 i)

lemma labelSpinor_unit (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (ω : Sites d L → Label (Sites d L)) (x : Sites d L) :
    ∑ i : Fin 2, ‖labelSpinor d L l v ω x i‖ ^ 2 = 1 := by
  have h1 : ∀ i : Fin 2, ‖labelSpinor d L l v ω x i‖ ^ 2 =
      ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 := fun i => by
    unfold labelSpinor; rw [Complex.norm_conj]
  simp_rw [h1]
  have hu := dirVec_unit (ω (cellIdx l v x)).1
  have he : ip (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v x)).1) =
      ((∑ i : Fin 2, ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul']
    push_cast; ring
  rw [he] at hu
  exact_mod_cast hu

lemma measurable_labelSpinor (v : Sites d L) (x : Sites d L) (i : Fin 2) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => labelSpinor d L l v ω x i) := by
  unfold labelSpinor
  refine Complex.continuous_conj.measurable.comp ?_
  refine ((continuous_apply i : Continuous fun z : Fin 2 → ℂ => z i).measurable).comp ?_
  exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply (cellIdx l v x)))

/-- Spin-projected hole-set amplitude `F_ω(X) = ⟨⨂_D b_{χ_D, B_D}, Ψ_X⟩`. -/
def labelAmp (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (X : Finset (Sites d L)) : ℂ :=
  ampl (cellIdx l v) X ω (holeVec φ X)

/-- Weight `W_ω = ∑_X |F_ω(X)|²` of the spin label `ω` in the wave `φ`. -/
def spinLabelWeight (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : ℝ :=
  ∑ X : Finset (Sites d L), ‖labelAmp d L l v φ ω X‖ ^ 2

lemma spinLabelWeight_nonneg (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    0 ≤ spinLabelWeight d L l v φ ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma labelAmp_eq_zero_of_holes {P : Finset (Sites d L) → Prop}
    {φ : TJConf (Sites d L) → ℂ} (hφ : ∀ η, ¬P (holes η) → φ η = 0)
    (v : Sites d L) (ω : Sites d L → Label (Sites d L))
    {X : Finset (Sites d L)} (hX : ¬P X) :
    labelAmp d L l v φ ω X = 0 := by
  have hvec : holeVec φ X = 0 := by
    funext σ
    rw [holeVec_eq]
    split_ifs with h
    · exact hφ (mkConf X σ) (by rwa [holes_mkConf])
    · rfl
  simp [labelAmp, ampl, hvec]

lemma isFiniteMeasure_allMeasure (d : Dim) (L : ℕ) [NeZero L] :
    IsFiniteMeasure (allMeasure (Sites d L) (Sites d L)) := by
  have : IsFiniteMeasure (labelMeasure (Sites d L)) := by
    unfold labelMeasure; infer_instance
  unfold allMeasure; infer_instance

private lemma prod_le_prod_real {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma norm_dirVec_coord_le_one (z : Dir) (i : Fin 2) : ‖dirVec z i‖ ≤ 1 := by
  have hu := dirVec_unit z
  have he : ip (dirVec z) (dirVec z) = ((∑ j : Fin 2, ‖dirVec z j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast; ring
  rw [he] at hu
  have h1 : ∑ j : Fin 2, ‖dirVec z j‖ ^ 2 = 1 := by exact_mod_cast hu
  have hle : ‖dirVec z i‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun j : Fin 2 => ‖dirVec z j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (dirVec z i)]

private lemma norm_flipVec_dirVec_le_one {V : Type*} [DecidableEq V]
    (z : Dir) (B : Finset V) (y : V) (i : Fin 2) :
    ‖flipVec (dirVec z) B y i‖ ≤ 1 := by
  unfold flipVec
  split_ifs
  · fin_cases i
    · simpa [perp] using norm_dirVec_coord_le_one z 1
    · simpa [perp] using norm_dirVec_coord_le_one z 0
  · exact norm_dirVec_coord_le_one z i

private lemma cellVec_entry_measurable_bounded {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) :
    (∀ σ : Cfg V, Measurable fun p : Label V => cellVec A p σ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Label V) (σ : Cfg V), ‖cellVec A p σ‖ ≤ M := by
  have hmeas_flip : ∀ (B : Finset V) (y : V) (j : Fin 2),
      Measurable (fun z : Dir => flipVec (dirVec z) B y j) := by
    intro B y j
    have hc : ∀ k : Fin 2, Measurable (fun z : Dir => dirVec z k) := fun k =>
      ((continuous_apply k : Continuous fun w : Fin 2 → ℂ => w k).measurable).comp measurable_dirVec
    unfold flipVec
    by_cases hy : y ∈ B
    · simp_rw [ite_eq_left hy]
      fin_cases j
      · exact (Complex.continuous_conj.measurable.comp (hc 1)).neg
      · exact Complex.continuous_conj.measurable.comp (hc 0)
    · simp_rw [ite_eq_right hy]; exact hc j
  refine ⟨fun σ => ?_, ?_⟩
  · have hdecomp : (fun p : Label V => cellVec A p σ) =
        fun p => ∑ B : Finset V, (if p.2 = B then (1 : ℂ) else 0) * cellVec A (p.1, B) σ := by
      funext p
      rw [Finset.sum_eq_single p.2 (fun B _ hB => by simp [Ne.symm hB]) (by simp)]
      simp
    rw [hdecomp]
    refine Finset.measurable_sum _ fun B _ => ?_
    have h1 : Measurable (fun p : Label V => if p.2 = B then (1 : ℂ) else 0) :=
      Measurable.ite ((measurableSet_singleton B).preimage measurable_snd)
        measurable_const measurable_const
    have h2 : Measurable (fun p : Label V => cellVec A (p.1, B) σ) := by
      unfold cellVec
      dsimp only
      by_cases hp : B ⊆ A ∧ 2 * B.card ≤ A.card
      · simp only [ite_eq_left hp, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        refine measurable_const.mul (Finset.measurable_sum _ fun τ _ => ?_)
        refine measurable_const.mul ?_
        unfold prodVec
        exact Finset.measurable_prod _ fun y _ => (hmeas_flip B y (τ y)).comp measurable_fst
      · simp only [ite_eq_right hp]; exact measurable_const
    exact h1.mul h2
  · let C : Finset V → Cfg V → ℝ := fun B σ =>
      Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) *
        ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * B.card) σ τ‖
    have hC0 : ∀ B σ, 0 ≤ C B σ := fun B σ =>
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    let M : ℝ := ∑ B : Finset V, ∑ σ : Cfg V, C B σ
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun σ _ => hC0 B σ
    refine ⟨M, hM0, fun p σ => ?_⟩
    by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
    · have hprod : ∀ τ : Cfg V, ‖prodVec A (dirVec p.1) p.2 τ‖ ≤ 1 := fun τ => by
        unfold prodVec
        rw [norm_prod]
        calc
          ∏ y ∈ A, ‖flipVec (dirVec p.1) p.2 y (τ y)‖ ≤ ∏ _y ∈ A, (1 : ℝ) :=
            prod_le_prod_real A _ _ (fun _ _ => norm_nonneg _) fun y _ =>
              norm_flipVec_dirVec_le_one p.1 p.2 y (τ y)
          _ = 1 := by simp
      have hmv : ‖(spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ‖ ≤
          ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * p.2.card) σ τ‖ := by
        change ‖∑ τ, spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ‖ ≤ _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hprod τ)
      have hcel : ‖cellVec A p σ‖ ≤ C p.2 σ := by
        simp only [cellVec, ite_eq_left hp, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left hmv (Real.sqrt_nonneg _)
      refine hcel.trans ?_
      calc
        C p.2 σ ≤ ∑ τ : Cfg V, C p.2 τ := Finset.single_le_sum (fun τ _ => hC0 p.2 τ) (Finset.mem_univ σ)
        _ ≤ M := Finset.single_le_sum
            (fun B _ => Finset.sum_nonneg fun τ _ => hC0 B τ) (Finset.mem_univ p.2)
    · simpa [cellVec, hp] using hM0

lemma measurable_labelAmp_bounded (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (X : Finset (Sites d L)) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => labelAmp d L l v φ ω X) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖labelAmp d L l v φ ω X‖ ≤ M := by
  have hh (k : Sites d L) := cellVec_entry_measurable_bounded (cellSites (cellIdx l v) X k)
  choose hmeas hbound using hh
  choose Mk hMk0 hMk using hbound
  refine ⟨?_, ?_⟩
  · unfold labelAmp ampl
    refine Finset.measurable_sum _ fun σ _ => ?_
    refine (Complex.continuous_conj.measurable.comp ?_).mul measurable_const
    exact Finset.measurable_prod _ fun k _ => (hmeas k σ).comp (measurable_pi_apply k)
  · refine ⟨∑ σ : Cfg (Sites d L), (∏ k : Sites d L, Mk k) * ‖holeVec φ X σ‖,
      Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Finset.prod_nonneg fun k _ => hMk0 k) (norm_nonneg _), fun ω => ?_⟩
    unfold labelAmp ampl
    calc
      ‖∑ σ, conj (∏ k, cellVec (cellSites (cellIdx l v) X k) (ω k) σ) * holeVec φ X σ‖
        ≤ ∑ σ, ‖conj (∏ k, cellVec (cellSites (cellIdx l v) X k) (ω k) σ) * holeVec φ X σ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ σ, (∏ k, Mk k) * ‖holeVec φ X σ‖ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul, Complex.norm_conj, norm_prod]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact prod_le_prod_real Finset.univ _ _ (fun _ _ => norm_nonneg _)
            fun k _ => hMk k (ω k) σ

lemma measurable_spinLabelWeight (v : Sites d L) (φ : TJConf (Sites d L) → ℂ) :
    Measurable (fun ω : Sites d L → Label (Sites d L) => spinLabelWeight d L l v φ ω) := by
  unfold spinLabelWeight
  exact Finset.measurable_sum _ fun X _ =>
    ((measurable_labelAmp_bounded v φ X).1.norm).pow_const 2

/-- Resolution of unity for any hole-set observable `g X` across `allMeasure`. -/
theorem integral_labelAmp_holes_expect (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (g : Finset (Sites d L) → ℝ) :
    Integrable (fun ω => ∑ X : Finset (Sites d L), g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
      (allMeasure (Sites d L) (Sites d L)) ∧
    (∫ ω, (∑ X : Finset (Sites d L), g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
      ∂allMeasure (Sites d L) (Sites d L)) =
      ∑ η : TJConf (Sites d L), g (holes η) * ‖φ η‖ ^ 2 := by
  have hi : ∀ X : Finset (Sites d L),
      Integrable (fun ω => g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
        (allMeasure (Sites d L) (Sites d L)) ∧
      (∫ ω, g X * ‖labelAmp d L l v φ ω X‖ ^ 2 ∂allMeasure (Sites d L) (Sites d L)) =
        g X * sqn (holeVec φ X) := by
    intro X
    obtain ⟨h1, h2⟩ := integral_ampl (cellIdx l v) X (holeVec φ X) (holeVec_dummy φ X)
    refine ⟨h1.const_mul (g X), ?_⟩
    unfold labelAmp
    rw [integral_const_mul, h2]
  have hsum_int : Integrable
      (fun ω => ∑ X ∈ (Finset.univ : Finset (Finset (Sites d L))),
        g X * ‖labelAmp d L l v φ ω X‖ ^ 2)
      (allMeasure (Sites d L) (Sites d L)) :=
    integrable_finsetSum _ fun X _ => (hi X).1
  refine ⟨hsum_int, ?_⟩
  rw [integral_finsetSum _ fun X _ => (hi X).1]
  simp_rw [(hi _).2]
  rw [sum_conf]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [holes_mkConf, sqn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [holeVec_eq]
  split_ifs <;> simp

theorem integral_spinLabelWeight (v : Sites d L) (φ : TJConf (Sites d L) → ℂ) :
    Integrable (spinLabelWeight d L l v φ) (allMeasure (Sites d L) (Sites d L)) ∧
    (∫ ω, spinLabelWeight d L l v φ ω ∂allMeasure (Sites d L) (Sites d L)) = nsq φ := by
  have h := integral_labelAmp_holes_expect (l := l) v φ (fun _ => 1)
  simp only [one_mul] at h
  exact h

/-- Normalized antisymmetric one-hole amplitude `(W_ω)^{-1/2} amp sg F_ω Y x` (zero when `W_ω = 0`). -/
def normOneHoleAmp (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (Y : Finset (Sites d L)) (x : Sites d L) : ℂ :=
  if spinLabelWeight d L l v φ ω = 0 then 0
  else ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) *
    amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x

/-- Conditional one-body hole density matrix `Γ_σ : Kernel d L` on `Orb d L`. -/
def rawDensityMatrix (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : Kernel d L :=
  Matrix.of fun p q =>
    ∑ Y : Finset (Sites d L),
      (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1) *
        star (labelSpinor d L l v ω q.1 q.2 * normOneHoleAmp d L l v φ ω Y q.1)

lemma rawDensityMatrix_isHermitian (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawDensityMatrix d L l v φ ω).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, rawDensityMatrix, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [star_mul', star_star, mul_comm]

lemma rawDensityMatrix_posSemidef (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (rawDensityMatrix d L l v φ ω).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rawDensityMatrix_isHermitian v φ ω, fun u => ?_⟩
  let z : Finset (Sites d L) → ℂ := fun Y =>
    ∑ p : Orb d L, star (u p) * (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1)
  have heq : star u ⬝ᵥ (rawDensityMatrix d L l v φ ω) *ᵥ u =
      ((∑ Y : Finset (Sites d L), ‖z Y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hz : ∀ Y, ((‖z Y‖ ^ 2 : ℝ) : ℂ) =
        (∑ p : Orb d L, star (u p) *
          (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1)) *
        (∑ q : Orb d L, star (labelSpinor d L l v ω q.1 q.2 * normOneHoleAmp d L l v φ ω Y q.1) *
          u q) := by
      intro Y
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      dsimp only [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    simp_rw [hz, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, rawDensityMatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Y _ => by ring
  rw [heq, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _,
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

lemma rawDensityMatrix_le_spinProjection (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (spinProjection (d := d) Finset.univ (labelSpinor d L l v ω) -
      rawDensityMatrix d L l v φ ω).PosSemidef := by
  have hP_herm : (spinProjection (d := d) Finset.univ (labelSpinor d L l v ω)).IsHermitian := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.conjTranspose_apply, spinProjection, Matrix.of_apply, Finset.mem_univ,
      and_true, rankOneProj]
    by_cases h : y = x
    · subst h; simp [star_mul', mul_comm]
    · simp [h, Ne.symm h]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hP_herm.sub (rawDensityMatrix_isHermitian v φ ω), fun u => ?_⟩
  let c : Sites d L → ℂ := fun x => ∑ i : Fin 2, star (u (x, i)) * labelSpinor d L l v ω x i
  have hPu : star u ⬝ᵥ (spinProjection (d := d) Finset.univ (labelSpinor d L l v ω)) *ᵥ u =
      ((∑ x : Sites d L, ‖c x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcx : ((‖c x‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : Fin 2, star (u (x, i)) * labelSpinor d L l v ω x i) *
        (∑ j : Fin 2, star (labelSpinor d L l v ω x j) * u (x, j)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      dsimp only [c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    rw [hcx, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, spinProjection, Matrix.of_apply, Finset.mem_univ,
      and_true, Pi.star_apply, rankOneProj]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hΓu : star u ⬝ᵥ (rawDensityMatrix d L l v φ ω) *ᵥ u =
      ((∑ Y : Finset (Sites d L), ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hz : ∀ Y,
        ((‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 : ℝ) : ℂ) =
        (∑ p : Orb d L, star (u p) *
          (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1)) *
        (∑ q : Orb d L, star (labelSpinor d L l v ω q.1 q.2 * normOneHoleAmp d L l v φ ω Y q.1) *
          u q) := by
      intro Y
      have hlhs : ∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x =
          ∑ p : Orb d L, star (u p) *
            (labelSpinor d L l v ω p.1 p.2 * normOneHoleAmp d L l v φ ω Y p.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [c]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    simp_rw [hz, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, rawDensityMatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Y _ => by ring
  have hpauli : ∑ Y : Finset (Sites d L),
      ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 ≤
      ∑ x : Sites d L, ‖c x‖ ^ 2 := by
    by_cases hW : spinLabelWeight d L l v φ ω = 0
    · have h0 : ∑ Y : Finset (Sites d L),
          ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun Y _ => ?_
        simp [normOneHoleAmp, hW]
      rw [h0]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hW_pos : 0 < spinLabelWeight d L l v φ ω :=
        lt_of_le_of_ne (spinLabelWeight_nonneg v φ ω) (Ne.symm hW)
      have hpull : ∀ Y, ‖∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x‖ ^ 2 =
          (1 / spinLabelWeight d L l v φ ω) *
            ‖∑ x : Sites d L, c x * amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2 := by
        intro Y
        have hsum : ∑ x : Sites d L, c x * normOneHoleAmp d L l v φ ω Y x =
            ((1 / Real.sqrt (spinLabelWeight d L l v φ ω) : ℝ) : ℂ) *
              ∑ x : Sites d L, c x * amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold normOneHoleAmp
          rw [ite_eq_right hW]
          ring
        rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          div_pow, one_pow, Real.sq_sqrt hW_pos.le]
      simp_rw [hpull, ← Finset.mul_sum]
      have hpb := pauli_bound (stdSign (Sites d L)).sgn (stdSign (Sites d L)).sq_one
        (stdSign (Sites d L)).anti (labelAmp d L l v φ ω) c
      change _ ≤ (∑ x, ‖c x‖ ^ 2) * spinLabelWeight d L l v φ ω at hpb
      have hdiv := mul_le_mul_of_nonneg_left hpb (show 0 ≤ 1 / spinLabelWeight d L l v φ ω by positivity)
      have hrhs : (1 / spinLabelWeight d L l v φ ω) *
          ((∑ x, ‖c x‖ ^ 2) * spinLabelWeight d L l v φ ω) = ∑ x, ‖c x‖ ^ 2 := by
        field_simp [hW_pos.ne']
      rwa [hrhs] at hdiv
  rw [Matrix.sub_mulVec, dotProduct_sub, hPu, hΓu, ← Complex.ofReal_sub, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
    by simp only [Complex.zero_im, Complex.ofReal_im]⟩

/-- The raw conditional one-body pair `(Γ_σ, P_σ)` with full support `Ω = Finset.univ`. -/
def rawPair (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : Pair d L where
  Ω := Finset.univ
  χ := labelSpinor d L l v ω
  unit := labelSpinor_unit d L l v ω
  F := posSemidefFactor (rawDensityMatrix_posSemidef d L l v φ ω)
  cap := by
    rw [posSemidefFactor_mul_conjTranspose]
    exact rawDensityMatrix_le_spinProjection d L l v φ ω

@[simp] lemma rawPair_Ω (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).Ω = Finset.univ := rfl

@[simp] lemma rawPair_χ (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).χ = labelSpinor d L l v ω := rfl

@[simp] lemma rawPair_Γ (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    (rawPair d L l v φ ω).Γ = rawDensityMatrix d L l v φ ω :=
  posSemidefFactor_mul_conjTranspose (rawDensityMatrix_posSemidef d L l v φ ω)

/-- Indicator `1_Ω : Sites d L → ℝ`. -/
def regionInd (Ω : Region d L) (x : Sites d L) : ℝ :=
  if x ∈ Ω then 1 else 0

omit [NeZero L] in
lemma regionInd_mem_Icc (Ω : Region d L) (x : Sites d L) :
    regionInd Ω x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold regionInd; split_ifs <;> constructor <;> norm_num

/-- The low-exchange truncated pair `(1_Ω Γ_σ 1_Ω, 1_Ω P_σ)` of Section 4.3, with support `Ω`. -/
def truncPair (d : Dim) (L l : ℕ) [NeZero L] (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) : Pair d L :=
  (rawPair d L l v φ ω).truncate (regionInd Ω) (regionInd_mem_Icc Ω)

@[simp] lemma truncPair_Ω (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (truncPair d L l v Ω φ ω).Ω = Ω := by
  ext x
  simp [truncPair, Pair.truncate, regionInd]

@[simp] lemma truncPair_χ (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    (truncPair d L l v Ω φ ω).χ = labelSpinor d L l v ω := rfl

lemma truncPair_Γ_apply (v : Sites d L) (Ω : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (a b : Orb d L) :
    (truncPair d L l v Ω φ ω).Γ a b =
      if a.1 ∈ Ω ∧ b.1 ∈ Ω then rawDensityMatrix d L l v φ ω a b else 0 := by
  unfold truncPair
  rw [Pair.truncate_kernel, rawPair_Γ]
  unfold regionInd
  by_cases ha : a.1 ∈ Ω <;> by_cases hb : b.1 ∈ Ω <;> simp [ha, hb]

/-! ### Part 4: Conditional hole-density identities and pointwise leaf bounds -/

lemma rawPair_site_diag (v : Sites d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) (x : Sites d L) :
    ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re =
      ∑ Y : Finset (Sites d L), ‖normOneHoleAmp d L l v φ ω Y x‖ ^ 2 := by
  rw [rawPair_Γ]
  simp only [rawDensityMatrix, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h1 : ∀ i : Fin 2,
      ((labelSpinor d L l v ω x i * normOneHoleAmp d L l v φ ω Y x) *
        star (labelSpinor d L l v ω x i * normOneHoleAmp d L l v φ ω Y x)).re =
      ‖labelSpinor d L l v ω x i‖ ^ 2 * ‖normOneHoleAmp d L l v φ ω Y x‖ ^ 2 := by
    intro i
    rw [RCLike.star_def, Complex.mul_conj', norm_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
  simp_rw [h1, ← Finset.sum_mul, labelSpinor_unit, one_mul]

/-- Weighted trace of `W_ω • rawPair.Γ` equals the `F_ω`-weighted sum of `∑_{x ∈ X} w(x)`,
holding for every `ω` (including `W_ω = 0`) with no division. -/
theorem spinLabelWeight_mul_rawPair_trace (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L))
    (w : Sites d L → ℝ) :
    spinLabelWeight d L l v φ ω *
      (∑ x : Sites d L, w x * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re) =
    ∑ X : Finset (Sites d L), (∑ x ∈ X, w x) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
  simp_rw [rawPair_site_diag]
  by_cases hW : spinLabelWeight d L l v φ ω = 0
  · rw [hW, zero_mul]
    have heach : ∀ X : Finset (Sites d L), ‖labelAmp d L l v φ ω X‖ ^ 2 = 0 := fun X =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hW X (Finset.mem_univ X)
    simp [heach]
  · have hW_pos : 0 < spinLabelWeight d L l v φ ω :=
      lt_of_le_of_ne (spinLabelWeight_nonneg v φ ω) (Ne.symm hW)
    have hnorm : ∀ Y x, ‖normOneHoleAmp d L l v φ ω Y x‖ ^ 2 =
        (1 / spinLabelWeight d L l v φ ω) *
          ‖amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2 := by
      intro Y x
      unfold normOneHoleAmp
      rw [ite_eq_right hW, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        div_pow, one_pow, Real.sq_sqrt hW_pos.le]
    simp_rw [hnorm, ← Finset.mul_sum]
    have hpull : ∑ x : Sites d L, w x *
        ((1 / spinLabelWeight d L l v φ ω) *
          ∑ Y, ‖amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2) =
        (1 / spinLabelWeight d L l v φ ω) *
          ∑ Y : Finset (Sites d L), ∑ x : Sites d L,
            w x * ‖amp (stdSign (Sites d L)).sgn (labelAmp d L l v φ ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    rw [hpull, sum_amp_sq (stdSign (Sites d L)).sgn (stdSign (Sites d L)).sq_one
      (labelAmp d L l v φ ω) w]
    field_simp [hW_pos.ne']

/-- Pointwise conditional trace identity when `0 < spinLabelWeight d L l v φ ω`. -/
theorem rawPair_weighted_trace_eq (v : Sites d L)
    (φ : TJConf (Sites d L) → ℂ) {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v φ ω) (w : Sites d L → ℝ) :
    ∑ x : Sites d L, w x * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re =
      (1 / spinLabelWeight d L l v φ ω) *
        ∑ X : Finset (Sites d L), (∑ x ∈ X, w x) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
  have hid := spinLabelWeight_mul_rawPair_trace (l := l) v φ ω w
  rw [← hid]
  field_simp [hW.ne']

/-- Pointwise preservation of any linear lower/upper bound on `blockCount χ_a X` in `rawPair`
for every label `ω` of positive weight. -/
theorem rawPair_blockCount_bounds {χ_a : Sites d L → ℝ} {lo hi : ℝ}
    (v : Sites d L) {φ : TJConf (Sites d L) → ℂ}
    (hsupp : ∀ η, φ η ≠ 0 → lo ≤ blockCount χ_a (holes η) ∧ blockCount χ_a (holes η) ≤ hi)
    {ω : Sites d L → Label (Sites d L)} (hW : 0 < spinLabelWeight d L l v φ ω) :
    lo ≤ ∑ x : Sites d L, χ_a x ^ 2 * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re ∧
      ∑ x : Sites d L, χ_a x ^ 2 * ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re ≤ hi := by
  rw [rawPair_weighted_trace_eq v φ hW (fun x => χ_a x ^ 2)]
  have heach : ∀ X : Finset (Sites d L),
      lo * ‖labelAmp d L l v φ ω X‖ ^ 2 ≤ (∑ x ∈ X, χ_a x ^ 2) * ‖labelAmp d L l v φ ω X‖ ^ 2 ∧
      (∑ x ∈ X, χ_a x ^ 2) * ‖labelAmp d L l v φ ω X‖ ^ 2 ≤ hi * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
    intro X
    by_cases hP : lo ≤ blockCount χ_a X ∧ blockCount χ_a X ≤ hi
    · exact ⟨mul_le_mul_of_nonneg_right hP.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right hP.2 (sq_nonneg _)⟩
    · have h0 : labelAmp d L l v φ ω X = 0 :=
        labelAmp_eq_zero_of_holes
          (P := fun Z => lo ≤ blockCount χ_a Z ∧ blockCount χ_a Z ≤ hi)
          (fun η hnot => by_contra fun hne => hnot (hsupp η hne)) v ω hP
      simp [h0]
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun X _ => (heach X).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun X _ => (heach X).2
  rw [← Finset.mul_sum] at hlo hhi
  change lo * spinLabelWeight d L l v φ ω ≤ _ at hlo
  change _ ≤ hi * spinLabelWeight d L l v φ ω at hhi
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1 / spinLabelWeight d L l v φ ω by positivity)
    rwa [show (1 / spinLabelWeight d L l v φ ω) * (lo * spinLabelWeight d L l v φ ω) = lo by
      field_simp [hW.ne']] at h1
  · have h1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 1 / spinLabelWeight d L l v φ ω by positivity)
    rwa [show (1 / spinLabelWeight d L l v φ ω) * (hi * spinLabelWeight d L l v φ ω) = hi by
      field_simp [hW.ne']] at h1

/-- For each positive-weight outcome `(v, ω)`, the support condition on `f`
gives the occupancy bounds for every full cube of `rawPair` in Lemma 4.5. -/
theorem rawPair_fits_full_of_support {q : ℕ} (D : Grid d L q)
    {J b : ℝ} (hJ : 0 < J) {u : Sites d L → Kind} {f : TJConf (Sites d L) → ℂ}
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    {a : Sites d L} (ha : a ∈ corners d L q) (hfull : u a = .full)
    (v : Sites d L)
    {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v f ω) :
    let m₀ := rhoStarConst d * width d J q ^ d.toNat
    (1 - b) * m₀ ≤
      ∑ x : Sites d L, D.χ a x ^ 2 *
        ∑ i : Fin 2, ((rawPair d L l v f ω).Γ (x, i) (x, i)).re ∧
    ∑ x : Sites d L, D.χ a x ^ 2 *
        ∑ i : Fin 2, ((rawPair d L l v f ω).Γ (x, i) (x, i)).re ≤
      (2 + b) * m₀ := by
  intro m₀
  have hm₀_pos : 0 < m₀ := by
    have hρ := Sec1.rhoStarConst_pos d
    have hR := polaronR_pos d (show 0 < 4 / J by positivity)
    have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
    dsimp only [m₀, width]; positivity
  refine rawPair_blockCount_bounds v ?_ hW
  intro η hne
  have hfit_a := hfits η hne a ha
  rw [hfull] at hfit_a
  simp only [Grid.fits, Grid.occ] at hfit_a
  exact ⟨(le_div_iff₀ hm₀_pos).mp hfit_a.1, (div_le_iff₀ hm₀_pos).mp hfit_a.2⟩

end SpinLabels

end WeakExchange.Flex
