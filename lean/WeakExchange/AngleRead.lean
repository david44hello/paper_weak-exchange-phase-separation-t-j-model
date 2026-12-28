-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleTransfer
public import WeakExchange.AngleMean
import Mathlib

/-! # The mean angle bound for the Sections 8 and 11 readings -/

@[expose] public section
noncomputable section
namespace WeakExchange.CrudeApply
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open Crude Wall Whitney JointState Reading WeakExchange.Geometry Filter Topology
open WeakExchange.AngleMean
open scoped ComplexConjugate

variable {d : Dim} {L kc l q m h : ℕ} [NeZero L] {ς ζ R τ M s : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The cell law and readings are related only by the actual geometry.
This applies to the two surfaces separately, with different sets of boxes. -/
theorem reading_angle {π : Law Ω} {I : Ω → Region d L} {c : Ω → Sites d L → ι}
    {A : Ω → Finset ι} {P : Ω → Finset (Region d L)} {C : ℝ}
    (hς : 0 < ς) (hshell : ((24 * (d.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hs : 0 < s) (hz : 0 < ζ) (hz' : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hd : 2^kc ∣ L) (hk : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R)
    (hk' : ς*ζ*R < ((2^(kc+1):ℕ):ℝ))
    (hlR : sigmaRadius d * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hlL : 96 * (d.toNat*l) + 8*l + 6 < L) (hzL : 1/4 * (ζ*R) + 6 < (L:ℝ))
    (hτ : 0 < τ)
    (he : ∀ a, 0 < π.weight a → ∀ x ∈ (I a)ᶜ, c a x ∈ A a)
    (hp : ∀ a, 0 < π.weight a → IsCellPartition d l (c a) (A a))
    (hdisj : ∀ a, 0 < π.weight a → (P a : Set (Region d L)).PairwiseDisjoint id)
    (hsize : ∀ a, 0 < π.weight a → ∀ D ∈ P a, l ^ d.toNat ≤ D.card)
    (hgeo : AngleSurfaceCellLaw d π I (fun a x y => c a x ≠ c a y) C s R l)
    (Y : Region d L) (ψ : State d L κ) :
    AngleMean π I c A P Y (angleMeanConst d C ς) ς ζ s R kc l τ ψ := by
  have hr := readingDecomp_of_cells π ψ hτ (by omega : 1 ≤ l) P hdisj hsize
  have h := lemma_10_2_actual_labels π I c A
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ κ)).toLinearIsometry
    hς hshell hs hz hz' hR hl hd hk hk' hlR hlL hzL Y
    (fun a ha => ⟨he a ha,hp a ha⟩) hgeo hr
  have heq (a : Ω) :
      (∑ t, singleAngle (I a) (c a) (A a) Y ς ζ R kc (paddedRead τ P ψ a t)) =
        ∑ t : ReadOutcome d L τ (P a),
          singleAngle (I a) (c a) (A a) Y ς ζ R kc (readWave d τ (P a) t ψ) :=
    paddedRead_sum τ P ψ a _ (singleAngle_zero ..)
  unfold AngleMean
  simp_rw [← heq,singleAngle_eq]
  exact h

theorem primary_angle {G : PlaneGrid d.toNat L} {O : Region d L}
    (hp : ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlq : 8*l ≤ q)
    (hO : G.IsBoxUnion O) {p : Fin d.toNat → Fin q → ℝ}
    (hw : IsBoundedShiftLaw d.toNat q M p)
    (hς : 0 < ς) (hshell : ((24 * (d.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hs : 0 < s) (hlo : s*R ≤ (q:ℝ))
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hd : 2^kc ∣ L) (hk : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R)
    (hk' : ς*ζ*R < ((2^(kc+1):ℕ):ℝ))
    (hlR : sigmaRadius d * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hlL : 96 * (d.toNat*l) + 8*l + 6 < L) (hzL : 1/4 * (ζ*R) + 6 < (L:ℝ))
    (hτ : 0 < τ) (Y : Region d L) (ψ : State d L κ) :
    AngleMean (draw L m l hw) (inside O) (fun a => boxAt hp a.2) (boxes O) (boxes O)
      Y (angleMeanConst d (geoConst d M) ς) ς ζ s R kc l τ ψ :=
  reading_angle hς hshell hs hz hz' hR hl hd hk hk' hlR hlL hzL hτ
    (fun a _ x hx => (exterior hp O a x).mp hx)
    (fun a _ => partition hp a.2 (by omega) _) (fun a _ => boxes_disjoint O a hp)
    (fun a _ => boxes_size O a hp)
    (angle_event hp hq hqL hgap hqh hlq hO hw hs (by linarith) hlo) Y ψ

end WeakExchange.CrudeApply
