-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRaw
public import WeakExchange.FlexTranslateRead
public import WeakExchange.GlueAverageDefectGauge
import Mathlib

/-! # Transport of smooth label weights and conditional raw density matrices -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin
open HubbardDoping.Body (ampl amp cellSites)
open TorusBox GlueAverage
open GlueAverage.Defect (tr move mem_move move_insert sg sg_eq sg_sq lineSign line_sq
  line_change rel rel_line shift_rel rel_sq cfg vec_cov labelsEquiv labels_apply pushLabel)
open scoped Matrix ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- A translated wave with its sign on each hole sector. The last identity is
the sign cancellation needed for off-diagonal entries of the one-body matrix. -/
structure WaveMove (r : Sites .d3 L) (f g : Wave .d3 L) where
  factor : Region .d3 L → ℝ
  wave : ∀ ξ, f ξ = factor (holes ξ) * g (pushConf (tr r) ξ)
  square : ∀ X, (factor X)^2 = 1
  line : ∀ Y : Region .d3 L, ∀ {x y}, x ∉ Y → y ∉ Y →
    lineSign (move r Y) (r+x) * lineSign (move r Y) (r+y) =
      factor (insert x Y) * factor (insert y Y) * (lineSign Y x * lineSign Y y)

def WaveMove.shifted (r : Sites .d3 L) (g : Wave .d3 L) : WaveMove r (shift r g) g where
  factor := sg r
  wave := by
    intro ξ
    change sign (tr r) ξ * _ = _
    rw [sg_eq]
  square := sg_sq r
  line := by
    intro Y x y hx hy
    rw [line_change r Y hx hy,mul_comm (sg r (insert y Y))]

def WaveMove.relative (t r : Sites .d3 L) (g : Wave .d3 L) :
    WaveMove r (shift (t+r) g) (shift t g) where
  factor := rel t r
  wave := shift_rel t r g
  square := rel_sq t r
  line := rel_line t r

variable [Mesh] {l : ℕ} {τ : ℝ} {r : Sites .d3 L} {f g : Wave .d3 L}

lemma sites_move (r v : Sites .d3 L) (l : ℕ) (X : Region .d3 L) (i : Sites .d3 L) :
    cellSites (cellIdx l (r+v)) (move r X) i = move r (cellSites (cellIdx l v) X i) := by
  ext y
  obtain ⟨x,rfl⟩ := (tr r).surjective y
  change r+x ∈ _ ↔ r+x ∈ _
  rw [mem_move]
  simp [HubbardDoping.Body.cellSites,idx_move]

/-- Raw pair from the unrestricted smooth reading. -/
def readRaw (l : ℕ) (τ : ℝ) (v : Sites .d3 L) (s : Outcome .d3 L l τ v)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (f : Wave .d3 L) :=
  rawPair .d3 L l v (readWave .d3 L l τ v Finset.univ s f) ω

lemma chi_move (r : Sites .d3 L) (f g : Wave .d3 L) (v : Sites .d3 L)
    (s : Outcome .d3 L l τ v) (ω : Sites .d3 L → Label (Sites .d3 L)) (x : Sites .d3 L) :
    (readRaw l τ (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω) g).χ (r+x) =
      (readRaw l τ v s ω f).χ x := by
  funext i
  simp only [readRaw,rawPair_χ,labelSpinor,idx_move,labels_apply,pushLabel]

namespace WaveMove
variable (H : WaveMove r f g) (v : Sites .d3 L) (s : Outcome .d3 L l τ v)
    (ω : Sites .d3 L → Label (Sites .d3 L))
include H

lemma label_move (X : Region .d3 L) :
    labelAmp .d3 L l v (readWave .d3 L l τ v Finset.univ s f) ω X =
      (H.factor X:ℂ) * labelAmp .d3 L l (r+v)
        (readWave .d3 L l τ (r+v) Finset.univ (moveOutcome l τ r v s) g)
        (labelsEquiv (tr r) ω) (move r X) := by
  unfold labelAmp ampl
  conv_rhs => enter [2]; rw [← (cfg (tr r)).sum_comp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [vec_move r H.factor v s H.wave,mul_left_comm]
  simp only [sites_move,labels_apply]
  simp only [move,vec_cov]

lemma weight_cov :
    spinLabelWeight .d3 L l v (readWave .d3 L l τ v Finset.univ s f) ω =
      spinLabelWeight .d3 L l (r+v)
        (readWave .d3 L l τ (r+v) Finset.univ (moveOutcome l τ r v s) g)
        (labelsEquiv (tr r) ω) := by
  unfold spinLabelWeight
  conv_rhs => rw [← Equiv.sum_comp (tr r).finsetCongr]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [H.label_move v s ω,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,H.square,one_mul]
  rfl

private def coeff (Y : Region .d3 L) (x : Sites .d3 L) :=
  lineSign Y x * H.factor (insert x Y) * lineSign (move r Y) (r+x)

omit [Mesh] in
private lemma coeff_mul {Y : Region .d3 L} {x y : Sites .d3 L} (hx : x ∉ Y) (hy : y ∉ Y) :
    H.coeff Y x * H.coeff Y y = 1 := by
  unfold coeff
  calc
    _ = (lineSign (move r Y) (r+x) * lineSign (move r Y) (r+y)) *
        (H.factor (insert x Y) * H.factor (insert y Y) * (lineSign Y x * lineSign Y y)) := by ring
    _ = _ := by rw [← H.line Y hx hy,← sq,mul_pow,line_sq,line_sq,one_mul]

private def readHole (l : ℕ) (τ : ℝ) (v : Sites .d3 L) (s : Outcome .d3 L l τ v)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (f : Wave .d3 L) :=
  normOneHoleAmp .d3 L l v (readWave .d3 L l τ v Finset.univ s f) ω

private lemma hole_move (Y : Region .d3 L) (x : Sites .d3 L) :
    readHole l τ v s ω f Y x =
      (H.coeff Y x : ℂ) * readHole l τ (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω)
        g (move r Y) (r+x) := by
  unfold readHole normOneHoleAmp
  rw [H.weight_cov v s ω]
  split
  · rw [mul_zero]
  unfold amp
  by_cases hx : x ∈ Y
  · rw [ite_eq_left hx,ite_eq_left ((mem_move r x Y).mpr hx),mul_zero,mul_zero]
  rw [ite_eq_right hx,ite_eq_right (mt (mem_move r x Y).mp hx),
    H.label_move v s ω,move_insert,smul_eq_mul,smul_eq_mul]
  have he : lineSign Y x * H.factor (insert x Y) =
      H.coeff Y x * lineSign (move r Y) (r+x) := by
    rw [coeff,mul_assoc _ (lineSign (move r Y) (r+x)),← sq,line_sq,mul_one]
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul,lineSign] at hc
  rw [← mul_assoc _ (↑(H.factor (insert x Y)) : ℂ),hc]
  ring

private lemma hole_product (Y : Region .d3 L) (x y : Sites .d3 L) :
    readHole l τ v s ω f Y x * star (readHole l τ v s ω f Y y) =
      readHole l τ (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω) g (move r Y) (r+x) *
        star (readHole l τ (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω) g
          (move r Y) (r+y)) := by
  rw [H.hole_move v s ω,H.hole_move v s ω,star_mul',RCLike.star_def,Complex.conj_ofReal,
    mul_mul_mul_comm,← Complex.ofReal_mul]
  by_cases hx : x ∈ Y
  · simp [readHole,normOneHoleAmp,amp,hx]
  by_cases hy : y ∈ Y
  · simp [readHole,normOneHoleAmp,amp,hy]
  rw [H.coeff_mul hx hy,Complex.ofReal_one,one_mul]

lemma gamma_move (x y : Sites .d3 L) (i j : Fin 2) :
    (readRaw l τ v s ω f).Γ (x,i) (y,j) =
      (readRaw l τ (r+v) (moveOutcome l τ r v s) (labelsEquiv (tr r) ω) g).Γ (r+x,i) (r+y,j) := by
  simp only [readRaw,rawPair_Γ,rawDensityMatrix,Matrix.of_apply]
  conv_rhs => rw [← Equiv.sum_comp (tr r).finsetCongr]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [labelSpinor,idx_move,labels_apply,pushLabel,star_mul']
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  exact congrArg₂ (· * ·) rfl (H.hole_product v s ω Y x y)

end WaveMove
end WeakExchange.Flex
