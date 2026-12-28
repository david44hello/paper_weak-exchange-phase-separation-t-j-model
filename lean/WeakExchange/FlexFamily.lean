-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted to translated rectangular partitions of variable side lengths.
module

public import WeakExchange.FlexRaw
public import WeakExchange.FlexBodyDefs
public import WeakExchange.FixedKinetic
import all HubbardTexture.Body.Window
import Mathlib

/-! # The weighted family of amplitudes on the same rectangular cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Outside TruncatedPair HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory HubbardTexture
open WeakExchange.FixedShift
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable [Mesh]

variable {L l : ℕ} [NeZero L]

def beta (l : ℕ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (Y : Finset (Sites .d3 L)) (x : Sites .d3 L) : ℂ :=
  (ϕ x : ℂ) * normOneHoleAmp .d3 L l v g ω Y x

lemma measured_factor (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    let p := scalePair (rawPair .d3 L l v g ω) ϕ hϕ
    let F := tensor p.χ (beta l v g ϕ ω)
    p.Γ = F * Fᴴ := by
  intro p F
  ext a b
  have he : p.χ = labelSpinor .d3 L l v ω := rfl
  unfold F
  rw [he]
  unfold p
  rw [scalePair_Γ_apply,rawPair_Γ]
  simp only [rawDensityMatrix,Matrix.of_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,tensor,beta,
    Finset.mul_sum,Finset.sum_mul,star_mul',RCLike.star_def,Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem qbar_eq (W : Window) (hα : W.α = HubbardTexture.alpha0)
    (R : ℝ) (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) (ϕ : Sites .d3 L → ℝ)
    (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R^2 * ∑ Y, torQbar W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * beta l v g ϕ ω Y x) := by
  have h := measured_factor (l := l) v g ϕ hϕ ω
  dsimp only at h
  rw [pair_qbar_eq_kernelQbar,h,← factorQbar_eq_kernelQbar]
  exact factor_average W hα _ rfl R _

/-- For a fixed label the amplitudes are the values of an antisymmetric function of the positions of the holes. -/
theorem amplAt_eq_amp {d L : ℕ} [NeZero L] (l : ℕ) (v : Tor d L) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) (ω : Tor d L → Label (Tor d L)) (Y : Finset (Tor d L)) (x : Tor d L) :
    amplAt l v Y (amp sg f Y) ω x = amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x := by
  by_cases hx : x ∈ Y
  · simp [amplAt, amp, hx, ampl]
  · simp only [amplAt, amp, ite_eq_right hx, ampl, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    ring

variable (v : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ)
  (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1)
  (ω : Sites .d3 L → Label (Sites .d3 L))

lemma beta_flip (Y : Region .d3 L) (x : Sites .d3 L) (hx : Flipped l v ω x) :
    beta l v g ϕ ω Y x = 0 := by
  classical
  let cell := cellIdx l v
  let X := insert x Y
  have hbad : ¬ (ω (cell x)).2 ⊆ cellSites cell X (cell x) := by
    intro hs
    have hm : x ∈ cellSites cell X (cell x) := hs hx
    exact (Finset.mem_filter.mp hm).2.2 (Finset.mem_insert_self x Y)
  have hzero : labelAmp .d3 L l v g ω (insert x Y) = 0 := by
    unfold labelAmp ampl
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hz : (∏ i, cellVec (cellSites cell X i) (ω i) σ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (cell x)) (by simp [cellVec,hbad])
    unfold X cell at hz
    simp [hz]
  simp [beta,normOneHoleAmp,amp,hzero]

lemma beta_mass :
    ∑ Y : Region .d3 L, ∑ x, ‖beta l v g ϕ ω Y x‖^2 =
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).localTrace Finset.univ := by
  rw [Finset.sum_comm,scalePair_localTrace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rawPair_site_diag,Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by simp [beta,mul_pow]

lemma mean_mass (l : ℕ) :
    (∫ ω, spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).localTrace Finset.univ
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)) = weightedOccupation ϕ g := by
  simp_rw [scalePair_localTrace,spinLabelWeight_mul_rawPair_trace]
  rw [weightedOccupation_eq_blockCount]
  exact (integral_labelAmp_holes_expect (l := l) v g (blockCount ϕ)).2

lemma family_at (Y : Region .d3 L) (x : Sites .d3 L) :
    amplAt l v Y (family g ϕ Y) ω x =
    (ϕ x:ℂ) * amp (stdSign _).sgn (labelAmp .d3 L l v g ω) Y x := by
  unfold labelAmp
  rw [← amplAt_eq_amp]
  simp only [family,amplAt,ampl,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma beta_denormalize (Y : Region .d3 L) (x : Sites .d3 L) :
    amplAt l v Y (family g ϕ Y) ω x =
      (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ) * beta l v g ϕ ω Y x := by
  rw [family_at]
  unfold beta normOneHoleAmp
  split_ifs with h
  · have hz (X : Region .d3 L) : labelAmp .d3 L l v g ω X = 0 := by
      have hle : ‖labelAmp .d3 L l v g ω X‖^2 ≤ spinLabelWeight .d3 L l v g ω :=
        Finset.single_le_sum (f := fun X => ‖labelAmp .d3 L l v g ω X‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      rw [h] at hle
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (labelAmp .d3 L l v g ω X)])
    simp [amp,hz]
  · have hn : (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne
        (spinLabelWeight_nonneg ..) (Ne.symm h))).ne'
    push_cast
    field_simp

lemma family_flip (Y : Region .d3 L) (x : Sites .d3 L) (hx : Flipped l v ω x) :
    amplAt l v Y (family g ϕ Y) ω x = 0 := by
  rw [beta_denormalize,beta_flip v g ϕ ω Y x hx,mul_zero]

lemma family_mass :
    ∑ Y : Region .d3 L, ∑ x, ‖amplAt l v Y (family g ϕ Y) ω x‖ ^ 2 =
      spinLabelWeight .d3 L l v g ω * (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).localTrace
        Finset.univ := by
  rw [← beta_mass]
  simp_rw [beta_denormalize,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (spinLabelWeight_nonneg (l := l) v g ω),Finset.mul_sum]

lemma family_energy (W : Window) (hα : W.α = HubbardTexture.alpha0) (R : ℝ) :
    spinLabelWeight .d3 L l v g ω *
      (scalePair (rawPair .d3 L l v g ω) ϕ hϕ).qbar W R Finset.univ =
      R^2 * ∑ Y : Region .d3 L, torQbar W.n W.s (cbar l v ω)
        (fun x i => cbar l v ω x i * amplAt l v Y (family g ϕ Y) ω x) := by
  rw [qbar_eq W hα,mul_left_comm,Finset.mul_sum]
  refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
  let c := (Real.sqrt (spinLabelWeight .d3 L l v g ω) : ℂ)
  let F := fun x i => cbar l v ω x i * beta l v g ϕ ω Y x
  have he : (fun x i => cbar l v ω x i * amplAt l v Y (family g ϕ Y) ω x) =
      fun x => c • F x := by
    funext x i
    erw [beta_denormalize v g ϕ ω Y x]
    simp only [F,c,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,HubbardTexture.torQbar_smul W.n W.s W.blocks W.first]
  have hn : ‖c‖^2 = spinLabelWeight .d3 L l v g ω := by
    simp [c,Real.sq_sqrt (spinLabelWeight_nonneg (l := l) v g ω)]
  rw [hn]

end WeakExchange.Flex
