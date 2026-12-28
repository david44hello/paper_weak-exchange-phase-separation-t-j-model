-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectGauge
import Mathlib

/-! # Covariance of the untruncated conditional one-body matrix -/

@[expose] public section
noncomputable section
namespace WeakExchange.GlueAverage.Defect
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

open WeakExchange.GlueAverage
open CellSurface GluePrice
open HubbardCoexistence.Phys.Plaquette

open HubbardCoexistence.Phys.Measurement TorusBox Outside
open HubbardDoping (mkConf holes_mkConf holeVec)
open HubbardDoping.Body (cellIdx fullCell)
open scoped Matrix ComplexConjugate

variable {L l N : ℕ} [NeZero L] [NeZero N]

open HubbardDoping.Spin
open HubbardDoping.Body (amp)

variable (t r v : Sites .d3 L) (s : Sites .d3 L → ZMod N)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (f : Wave .d3 L) (l : ℕ)

def coeff (t r : Sites .d3 L) (Y : Region .d3 L) (x : Sites .d3 L) :=
  lineSign Y x * rel t r (insert x Y) * lineSign (move r Y) (r+x)

lemma coeff_mul {Y : Region .d3 L} {x y : Sites .d3 L} (hx : x ∉ Y) (hy : y ∉ Y) :
    coeff t r Y x * coeff t r Y y = 1 := by
  have h := rel_line t r Y hx hy
  unfold coeff
  calc
    _ = (lineSign (move r Y) (r+x) * lineSign (move r Y) (r+y)) *
        (rel t r (insert x Y) * rel t r (insert y Y) * (lineSign Y x * lineSign Y y)) := by ring
    _ = _ := by rw [← h,← sq,mul_pow,line_sq,line_sq,one_mul]

def holeAmp (l N : ℕ) [NeZero N] (v : Sites .d3 L) (s : Sites .d3 L → ZMod N)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (f : Wave .d3 L) :=
  normOneHoleAmp .d3 L l v (readWave .d3 L l N v Finset.univ s f) ω

lemma hole_move (Y : Region .d3 L) (x : Sites .d3 L) :
    holeAmp l N v s ω (shift (t+r) f) Y x =
      (coeff t r Y x : ℂ) * holeAmp l N (r+v) s (labelsEquiv (tr r) ω)
        (shift t f) (move r Y) (r+x) := by
  unfold holeAmp normOneHoleAmp
  rw [weight_cov r (rel t r) v s ω l (shift_rel t r f) (rel_sq t r)]
  split
  · rw [mul_zero]
  unfold amp
  by_cases hx : x ∈ Y
  · rw [ite_eq_left hx,ite_eq_left ((mem_move r x Y).mpr hx),mul_zero,mul_zero]
  rw [ite_eq_right hx,ite_eq_right (mt (mem_move r x Y).mp hx),
    label_move r (rel t r) v s ω l (shift_rel t r f),move_insert,smul_eq_mul,smul_eq_mul]
  have he : lineSign Y x * rel t r (insert x Y) =
      coeff t r Y x * lineSign (move r Y) (r+x) := by
    rw [coeff,mul_assoc _ (lineSign (move r Y) (r+x)),← sq,line_sq,mul_one]
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul,lineSign] at hc
  rw [← mul_assoc _ (↑(rel t r (insert x Y)) : ℂ),hc]
  ring

lemma hole_product (Y : Region .d3 L) (x y : Sites .d3 L) :
    holeAmp l N v s ω (shift (t+r) f) Y x * star (holeAmp l N v s ω (shift (t+r) f) Y y) =
      holeAmp l N (r+v) s (labelsEquiv (tr r) ω) (shift t f) (move r Y) (r+x) *
        star (holeAmp l N (r+v) s (labelsEquiv (tr r) ω) (shift t f) (move r Y) (r+y)) := by
  rw [hole_move,hole_move,star_mul',RCLike.star_def,Complex.conj_ofReal,mul_mul_mul_comm,
    ← Complex.ofReal_mul]
  by_cases hx : x ∈ Y
  · simp [holeAmp,normOneHoleAmp,amp,hx]
  by_cases hy : y ∈ Y
  · simp [holeAmp,normOneHoleAmp,amp,hy]
  rw [coeff_mul t r hx hy,Complex.ofReal_one,one_mul]

def raw (l N : ℕ) [NeZero N] (v : Sites .d3 L) (s : Sites .d3 L → ZMod N)
    (ω : Sites .d3 L → Label (Sites .d3 L)) (f : Wave .d3 L) :=
  rawPair .d3 L l v (readWave .d3 L l N v Finset.univ s f) ω

lemma chi_move (x : Sites .d3 L) :
    (raw l N (r+v) s (labelsEquiv (tr r) ω) (shift t f)).χ (r+x) =
      (raw l N v s ω (shift (t+r) f)).χ x := by
  funext i
  simp only [raw,rawPair,labelSpinor,idx,labels_apply,pushLabel]

lemma gamma_move (x y : Sites .d3 L) (i j : Fin 2) :
    (raw l N v s ω (shift (t+r) f)).Γ (x,i) (y,j) =
      (raw l N (r+v) s (labelsEquiv (tr r) ω) (shift t f)).Γ (r+x,i) (r+y,j) := by
  simp only [raw,rawPair_Γ,rawDensityMatrix,Matrix.of_apply]
  conv_rhs => rw [← Equiv.sum_comp (tr r).finsetCongr]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [labelSpinor,idx,labels_apply,pushLabel,star_mul']
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  exact congrArg₂ (· * ·) rfl (hole_product t r v s ω f l Y x y)

end WeakExchange.GlueAverage.Defect
