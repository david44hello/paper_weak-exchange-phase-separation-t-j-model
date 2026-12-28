-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexMatch
public import WeakExchange.FlexLaw
import Mathlib

/-! # The smooth reading law in mesh coordinates -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body (allMeasure)
open WeakExchange.Geometry ReadingMatch
open scoped Classical

variable {d : Dim} {L l m : ℕ} [NeZero L] {τ : ℝ}

/-- The family used by the mesh reading law is exactly the geometric family. -/
lemma jitter_parts (d : Dim) (hp : ValidCellParams L m l) (ω : PartSample d.toNat L m l) :
    let _ : Mesh := jitterMesh hp ω
    parts d L l (jitterV hp ω) = (partReadCells (d := d) hp ω).P :=
  jitter_cells hp ω

/-- Window indices written as residues for the setup and as finite ordinals
for the mesh law. -/
def jitterOutcomeEquiv (d : Dim) (τ : ℝ) (hp : ValidCellParams L m l)
    (ω : PartSample d.toNat L m l) :
    let _ : Mesh := jitterMesh hp ω
    (↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ)) ≃
      Outcome d L l τ (jitterV hp ω) :=
  ((partReadCells (d := d) hp ω).windowEquiv τ).trans
    (castReadOutcome (d := d) (τ := τ) (jitter_parts d hp ω).symm)

private lemma cast_reading {P Q : Finset (Region d L)} (h : P = Q)
    (s : Reading.ReadOutcome d L τ P) (f : Wave d L) :
    Reading.readWave d τ Q (castReadOutcome h s) (fun η => (f η : ℂ)) =
        Reading.readWave d τ P s (fun η => (f η : ℂ)) ∧
      Reading.lowExchangeRegion Q (castReadOutcome h s) = Reading.lowExchangeRegion P s := by
  subst Q
  exact ⟨rfl, rfl⟩

/-- The classification mask cuts down the low-exchange region only. -/
theorem jitter_reading (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L) (Z : Region d L)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ)) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    let v := jitterV hp ω
    let t := jitterOutcomeEquiv d τ hp ω s
    readWave d L l τ v Z t f = (M.postRead s ()).ofLp ∧
      lowExchangeRegion d L l τ v Z t = M.fullOmega s ∩ Z := by
  let A := partReadCells (d := d) hp ω
  have h := cast_reading (jitter_parts d hp ω).symm (A.windowEquiv τ s) f
  exact ⟨h.1.trans (A.postRead_eq hτ (waveAmp f) s ()).symm,
    congrArg (· ∩ Z) (h.2.trans (A.fullOmega_eq hτ (waveAmp f) s).symm)⟩

/-- Apply `.1` for integrability in either direction or `.2` to rewrite an integral. -/
theorem jitter_spin_match_law (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L) (Z : Region d L)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ))
    (Φ : Pair d L → ℝ) (hΦ : FactorInvariant Φ) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    let v := jitterV hp ω
    let g := readWave d L l τ v Z (jitterOutcomeEquiv d τ hp ω s) f
    SpinMatch
      (fun p => spinLabelWeight d L l v g p * Φ (rawPair d L l v g p))
      (fun q => M.fullWeight (s, q) * Φ (M.fullPair (s, q))) := by
  dsimp only
  rw [(jitter_reading hp hτ ω f Z s).1]
  exact jitter_spin_match hp hτ ω f s Φ hΦ

/-- Complete reading match for the actual masked bad-cell indicator. -/
theorem jitter_badAt_match (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L) (Z : Region d L)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ))
    (R η : ℝ) (B : Region d L) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    let v := jitterV hp ω
    let t := jitterOutcomeEquiv d τ hp ω s
    let g := readWave d L l τ v Z t f
    let Ω := lowExchangeRegion d L l τ v Z t
    SpinMatch
      (fun p => spinLabelWeight d L l v g p *
        (if (rawPair d L l v g p).badAt Ω R η B then 1 else 0))
      (fun q => M.fullWeight (s, q) *
        (if (M.fullPair (s, q)).badAt (M.fullOmega s ∩ Z) R η B then 1 else 0)) := by
  dsimp only
  rw [(jitter_reading hp hτ ω f Z s).2]
  exact jitter_spin_match_law hp hτ ω f Z s _ (factorInvariant_badAt _ R η B)

/-- Sum the mesh law over all smooth windows, transporting integrability down
to every spin slice. Here the test may also depend on the masked low region. -/
theorem jitter_spin_sum (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : Wave d L) (Z : Region d L)
    (Φ : Region d L → Pair d L → ℝ) (hΦ : ∀ Ω, FactorInvariant (Φ Ω)) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (waveAmp f)
    let v := jitterV hp ω
    let P := fun (t : Outcome d L l τ v) (p : Sites d L → Label (Sites d L)) =>
      let g := readWave d L l τ v Z t f
      spinLabelWeight d L l v g p *
        Φ (lowExchangeRegion d L l τ v Z t) (rawPair d L l v g p)
    let Q := fun σ : M.FullLabel => M.fullWeight σ * Φ (M.fullOmega σ.1 ∩ Z) (M.fullPair σ)
    Integrable Q M.fullMeasure →
      (∀ t, Integrable (P t) (allMeasure (Sites d L) (Sites d L))) ∧
      (∑ t, ∫ p, P t p ∂allMeasure (Sites d L) (Sites d L)) = ∫ σ, Q σ ∂M.fullMeasure := by
  intro inst M v P Q hQ
  let e := jitterOutcomeEquiv d τ hp ω
  have hmatch (s : M.P₀ → ZMod M.N) :
      SpinMatch (P (e s)) (fun q => Q (s, q)) := by
    dsimp only [P, Q, e]
    rw [(jitter_reading hp hτ ω f Z s).2]
    exact jitter_spin_match_law hp hτ ω f Z s _ (hΦ _)
  change Integrable Q (Measure.count.prod (allMeasure (Sites d L) M.ι)) at hQ
  constructor
  · intro t
    obtain ⟨s, rfl⟩ := e.surjective t
    exact (hmatch s).1.mpr (Measure.ae_count_iff.mp hQ.prod_right_ae s)
  · rw [← Equiv.sum_comp e, SpinMeasurementSetup.fullMeasure, integral_prod _ hQ, integral_count]
    exact Finset.sum_congr rfl fun s _ => (hmatch s).2

end WeakExchange.Flex
