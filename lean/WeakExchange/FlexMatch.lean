-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexJitter
public import WeakExchange.FlexPad
public import WeakExchange.FlexMatchPair
public import WeakExchange.ReadingMatchBridge
public import WeakExchange.ReadingMatchSurface
import Mathlib

/-! # Complete smooth readings on a jittered mesh -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body (allMeasure)
open WeakExchange.Geometry ReadingMatch
open scoped Classical

variable {d : Dim} {L l m : ℕ} [NeZero L] {τ : ℝ}

theorem jitter_cellIdx_eq_partCellIdx (hp : ValidCellParams L m l)
    (ω : PartSample d.toNat L m l) :
    @cellIdx (jitterMesh hp ω) d.toNat L l (jitterV hp ω) =
      padCellIdx L ∘ (partCellIdx (d := d) hp ω) :=
  jitter_cellIdx_eq_comp hp ω _ fun x => (mem_cell_iff_partCellIdx (d := d) hp ω _ x).mpr rfl

/-- Padded and compact spin integrals have the same domain of integrability
and the same value. The first projection transports integrability and the
second rewrites the integral. -/
abbrev SpinMatch {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (P : (V → Label V) → ℝ) (Q : (ι → Label V) → ℝ) : Prop :=
  (Integrable P (allMeasure V V) ↔ Integrable Q (allMeasure V ι)) ∧
    (∫ p, P p ∂allMeasure V V) = ∫ q, Q q ∂allMeasure V ι

/-- Arbitrary tests of the complete pair, using its Hermitian square factor
on both sides. The reading outcome is fixed throughout this integral. -/
theorem jitter_spin_match_fullFactor (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ))
    (Φ : Pair d L → ℝ) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    let v := jitterV hp ω
    let g : TJConf (Sites d L) → ℂ := M.postRead s ()
    SpinMatch
      (fun p => spinLabelWeight d L l v g p * Φ (fullFactor (rawPair d L l v g p)))
      (fun q => M.fullWeight (s, q) * Φ (M.fullPair (s, q))) := by
  intro inst M v g
  let e := padCellIdx (d := d.toNat) (m := m) L
  have he : Function.Injective e := padCellIdx_injective hp
  have hi : cellIdx l v = e ∘ M.cell := jitter_cellIdx_eq_partCellIdx (d := d) hp ω
  apply Pad.transport he
  intro q b
  let p := Pad.join he (q, b)
  have hc : labelSpinor d L l v p = M.fullSpinor q := by
    funext x
    have hx : p (cellIdx l v x) = q (M.cell x) :=
      (congrArg p (congrFun hi x)).trans (Pad.join_left he q b (M.cell x))
    exact congrArg (fun r : Label (Sites d L) => conjDirVec r.1) hx
  have ha (X : Finset (Sites d L)) :
      labelAmp d L l v g p X = if Pad.Good b then M.fullAmp (s, q) () X else 0 := by
    rw [labelAmp, hi]
    exact Pad.ampl_join he M.cell X q b (holeVec g X)
  change spinLabelWeight d L l v g p * Φ (fullFactor (rawPair d L l v g p)) = _
  by_cases hb : Pad.Good b
  · have hF : labelAmp d L l v g p = M.fullAmp (s, q) () := by
      funext X
      rw [ha, ite_eq_left hb]
    rw [ite_eq_left hb, spinLabelWeight_eq_holeWeight v g p (M.fullAmp (s, q)) hF,
      fullFactor_rawPair v g p (M.fullAmp (s, q)) (M.fullSpinor q) (M.fullSpinor_unit q) hF hc]
    rfl
  · simp [spinLabelWeight, ha, hb]

/-- Equality with the original raw pair for every test of the support,
spinors and one-body density. No measurability or integrability assumption
is required for the test. -/
theorem jitter_spin_match (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ))
    (Φ : Pair d L → ℝ) (hΦ : FactorInvariant Φ) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    let v := jitterV hp ω
    let g : TJConf (Sites d L) → ℂ := M.postRead s ()
    SpinMatch
      (fun p => spinLabelWeight d L l v g p * Φ (rawPair d L l v g p))
      (fun q => M.fullWeight (s, q) * Φ (M.fullPair (s, q))) := by
  simpa only [hΦ.fullFactor_eq] using jitter_spin_match_fullFactor hp hτ ω f s Φ

/-- The bad-cell classification with the support mask fixed depends only on the spinors and density. -/
lemma factorInvariant_badAt (Ω : Region d L) (R η : ℝ) (B : Region d L) :
    FactorInvariant (fun p : Pair d L => if p.badAt Ω R η B then 1 else 0) := by
  intro p q _ hc hΓ
  have h : p.badAt Ω R η B ↔ q.badAt Ω R η B := by
    simp only [Pair.badAt, Pair.fullAt, Pair.emptyAt, Pair.localTrace, hc, hΓ]
  exact if_congr h rfl rfl

/-- The outcome form used by `Reading.readWave`. -/
theorem jitter_spin_match_readWave (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ))
    (Φ : Pair d L → ℝ) (hΦ : FactorInvariant Φ) :
    let _ : Mesh := jitterMesh hp ω
    let A := partReadCells (d := d) hp ω
    let M := A.setup hτ (waveAmp f)
    let v := jitterV hp ω
    let g := Reading.readWave d τ A.P (A.windowEquiv τ s) (fun η => (f η : ℂ))
    SpinMatch
      (fun p => spinLabelWeight d L l v g p * Φ (rawPair d L l v g p))
      (fun q => M.fullWeight (s, q) * Φ (M.fullPair (s, q))) := by
  have h := jitter_spin_match hp hτ ω f s Φ hΦ
  dsimp only at h
  rw [(partReadCells hp ω).postRead_eq hτ (waveAmp f) s ()] at h
  exact h

end WeakExchange.Flex
