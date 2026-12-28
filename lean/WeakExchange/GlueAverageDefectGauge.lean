-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.GlueAverageDefectLabel
import Mathlib

/-! # Relative vacancy gauges of two translated waves -/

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

def sg (r : Sites .d3 L) (X : Region .d3 L) :=
  sign (tr r) (mkConf X (fun _ => 0))

lemma sg_eq (r : Sites .d3 L) (η : TJConf (Sites .d3 L)) :
    sign (tr r) η = sg r (holes η) :=
  (holeSign_gauge (stdSign _) (comapSign (tr r) (stdSign _))).choose_spec.2.1 _ _
    (holes_mkConf _ _).symm

lemma sg_sq (r : Sites .d3 L) (X : Region .d3 L) : (sg r X)^2 = 1 := sign_sq _ _

def lineSign (Y : Region .d3 L) (x : Sites .d3 L) :=
  ∏ z ∈ Y, (stdSign (Sites .d3 L)).sgn z x

lemma line_sq (Y : Region .d3 L) (x : Sites .d3 L) : (lineSign Y x)^2 = 1 := by
  rw [sq,lineSign,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => (stdSign (Sites .d3 L)).sq_one z x

omit [NeZero L] in
lemma move_insert (r x : Sites .d3 L) (Y : Region .d3 L) :
    move r (insert x Y) = insert (r+x) (move r Y) := Finset.map_insert _ _ _

lemma line_change (r : Sites .d3 L) (Y : Region .d3 L) {x y : Sites .d3 L}
    (hx : x ∉ Y) (hy : y ∉ Y) :
    lineSign (move r Y) (r+x) * lineSign (move r Y) (r+y) =
      sg r (insert y Y) * sg r (insert x Y) * (lineSign Y x * lineSign Y y) := by
  by_cases hxy : y = x
  · subst y
    rw [← sq,← sq,← sq,line_sq,line_sq,sg_sq,one_mul]
  let η := mkConf (insert x Y) (fun _ => 0)
  have he : holes η = insert x Y := holes_mkConf _ _
  have hx' : η x = none := by simp [η,mkConf]
  have hy' : η y ≠ none := by simp [η,mkConf,hy,hxy]
  have hh : holes (swapAt x y η) = insert y Y := by
    rw [holes_swapAt_hop hx' hy',he,hopTo,Finset.erase_insert hx]
  have hs : holeSign (comapSign (tr r) (stdSign _)) x y η =
      sign (tr r) (swapAt x y η) * sign (tr r) η * holeSign (stdSign _) x y η :=
    (holeSign_gauge (stdSign _) (comapSign (tr r) (stdSign _))).choose_spec.2.2 _ _ _ hx' hy'
  rw [sg_eq,sg_eq,hh,he] at hs
  simp only [holeSign,he,Finset.erase_insert hx,Finset.prod_mul_distrib] at hs
  simp only [lineSign,move,Finset.prod_map]
  exact hs

def rel (t r : Sites .d3 L) (X : Region .d3 L) := sg (t+r) X * sg t (move r X)

lemma rel_sq (t r : Sites .d3 L) (X : Region .d3 L) : (rel t r X)^2 = 1 := by
  rw [rel,mul_pow,sg_sq,sg_sq,mul_one]

omit [NeZero L] in
lemma move_move (t r : Sites .d3 L) (Y : Region .d3 L) :
    move t (move r Y) = move (t+r) Y := by
  ext z
  obtain ⟨x,rfl⟩ := (tr (t+r)).surjective z
  change t+r+x ∈ _ ↔ t+r+x ∈ _
  rw [mem_move (t+r),add_assoc,mem_move,mem_move]

lemma rel_line (t r : Sites .d3 L) (Y : Region .d3 L) {x y : Sites .d3 L}
    (hx : x ∉ Y) (hy : y ∉ Y) :
    lineSign (move r Y) (r+x) * lineSign (move r Y) (r+y) =
      rel t r (insert x Y) * rel t r (insert y Y) * (lineSign Y x * lineSign Y y) := by
  have h₁ := line_change (t+r) Y hx hy
  have h₂ := line_change t (move r Y) (x := r+x) (y := r+y) (by simpa using hx) (by simpa using hy)
  rw [move_move,← add_assoc,← add_assoc,← move_insert,← move_insert,h₁] at h₂
  let a := sg t (move r (insert y Y))
  let b := sg t (move r (insert x Y))
  have ha : a^2 = 1 := sg_sq _ _
  have hb : b^2 = 1 := sg_sq _ _
  have hh := congrArg (fun u => (a*b)*u) h₂.symm
  change a*b*(a*b*_) = _ at hh
  rw [← mul_assoc,← sq,mul_pow,ha,hb,one_mul,one_mul] at hh
  exact hh.trans (by unfold rel a b; ring)

lemma shift_rel (t r : Sites .d3 L) (f : Wave .d3 L) (η : TJConf (Sites .d3 L)) :
    shift (t+r) f η = rel t r (holes η) * shift t f (pushConf (tr r) η) := by
  have he : pushConf (tr t) (pushConf (tr r) η) = pushConf (tr (t+r)) η := by
    funext y
    obtain ⟨x,rfl⟩ := (tr (t+r)).surjective y
    rw [pushConf_apply]
    change pushConf (tr t) (pushConf (tr r) η) (t+r+x) = _
    rw [add_assoc]
    exact (pushConf_apply (tr t) _ (r+x)).trans (pushConf_apply (tr r) _ x)
  unfold shift pull rel
  rw [sg_eq,sg_eq,he,holes_pushConf]
  change _ = _ * (sg t (move r (holes η)) * _)
  rw [mul_assoc (sg (t+r) _),← mul_assoc (sg t _),← sq,sg_sq,one_mul]

end WeakExchange.GlueAverage.Defect
