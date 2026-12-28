-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLeakWeighted
public import WeakExchange.AbsorbDist
import Mathlib

/-! # Smooth readings restricted to the nonvoid zone in Section 4

The read family is arbitrary. We may take all cells, then count only low
windows on cells inside the zone. We may also read just those cells. -/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open Outside (nonVoidZone nonVoidCubes siteCorner siteCorner_mem_corners mem_cube_siteCorner
  weightedKinetic)
open scoped Classical

variable {d : Dim} {L l q : ℕ} [NeZero L] {τ J b : ℝ} {P : Finset (Region d L)}
    {u : Sites d L → Kind} {f : Wave d L}

lemma readWave_cplx (s : ReadOutcome d L τ P) (g : Wave d L) :
    readWave d τ P s (cplx g).ofLp = (cplx (readWave d τ P s g)).ofLp := by
  funext η
  simp [readWave, realMatAct, cplx, Complex.real_smul]

lemma siteWt_readWave_cplx (s : ReadOutcome d L τ P) (g : Wave d L) (x : Sites d L) :
    Exclusion.siteWt (readWave d τ P s (cplx g).ofLp) x =
      Exclusion.siteWt (readWave d τ P s g) x := by
  rw [readWave_cplx]
  simp [Exclusion.siteWt, cplx, Complex.norm_real]

lemma occupation_readWave_cplx (s : ReadOutcome d L τ P) (g : Wave d L) (Y : Region d L) :
    occupation d Y (readWave d τ P s (cplx g).ofLp) = occupation d Y (readWave d τ P s g) := by
  simp only [Crude.occupation_eq_sum_siteWt, siteWt_readWave_cplx]

/-- Low cells wholly inside Z, without changing any of the measured waves. -/
def lowInZone (Z : Region d L) (P : Finset (Region d L)) (s : ReadOutcome d L τ P) :
    Region d L :=
  ((lowExchangeCells P s).filter fun B => B ⊆ Z).biUnion id

lemma cell_subset_nonVoidZone (D : Grid d L q) (h2 : 2*l ≤ q)
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    {x : Sites d L} (hn : Exclusion.siteWt f x ≠ 0) {B : Region d L}
    (hdiam : ∀ y ∈ B, torusMaxDist x y ≤ 2*l) :
    B ⊆ nonVoidZone d L q u := by
  have hex : ∃ η : TJConf (Sites d L), η x = none ∧ f η ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hn (Finset.sum_eq_zero fun η _ => ?_)
    by_cases hx : η x = none
    · simp [hx, hall η hx]
    · simp [hx]
  obtain ⟨η,hx,hf⟩ := hex
  have hc := (Outside.hole_mem_nonVoidZone D (hfits η hf)
    (x := x) (by simp [holes,hx])).1
  intro y hy
  refine Finset.mem_biUnion.mpr ⟨_,hc,?_⟩
  have hcy := siteCorner_mem_corners D.positive y
  have hxy := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1) D.positive D.divides
    hcy (siteCorner_mem_corners D.positive x) (mem_cube_siteCorner D.positive y)
    (mem_cube_siteCorner D.positive x) (by
      rw [Whitney.torusMaxDist_comm, one_mul]
      exact (hdiam y hy).trans h2)
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨hcy,by simpa only [one_mul] using hxy⟩,
    mem_cube_siteCorner D.positive y⟩

/-- All cells carrying holes are kept by the nonvoid-zone selection. -/
lemma keepsLow_nonVoidZone (D : Grid d L q) (h2 : 2*l ≤ q)
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    (hdiam : ∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, torusMaxDist x y ≤ 2*l) :
    KeepsLow f (lowInZone (τ := τ) (nonVoidZone d L q u) P) := by
  intro s x hn hx
  obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, cell_subset_nonVoidZone D h2
    hfits hn (hdiam B (Finset.mem_filter.mp hB).1 x hxB)⟩, hxB⟩

lemma cover_nonVoidZone (D : Grid d L q) (h2 : 2*l ≤ q)
    (hfits : ∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η))
    (hcover : P.biUnion id = Finset.univ)
    (hdiam : ∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, torusMaxDist x y ≤ 2*l)
    (x : Sites d L) (hn : Exclusion.siteWt f x ≠ 0) :
    x ∈ (P.filter fun B => B ⊆ nonVoidZone d L q u).biUnion id := by
  have hx : x ∈ P.biUnion id := hcover.symm ▸ Finset.mem_univ x
  obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, cell_subset_nonVoidZone D h2
    hfits hn (hdiam B hB x hxB)⟩, hxB⟩

/-- Local Section 4 leakage in the normalization of the cube kinetic energy. -/
theorem local_leakage_nonVoidZone (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l q : ℕ} [NeZero L] {τ r R J b : ℝ}
      {P : Finset (Region d L)} (D : Grid d L q) {u : Sites d L → Kind},
    0 < τ → 1 ≤ l → 2*l ≤ q → 20 * (2*l + 2) ≤ L → (loopLen d.toNat (2*l) : ℝ) ≤ r →
    0 < R → (P : Set (Region d L)).PairwiseDisjoint id → P.biUnion id = Finset.univ →
    (∀ B ∈ P, l ^ d.toNat ≤ B.card) →
    (∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, torusMaxDist x y ≤ 2*l) →
    ∀ (A : Region d L) (f : Wave d L),
    (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) →
    (∑ s : ReadOutcome d L τ P,
      occupation d (A \ lowInZone (nonVoidZone d L q u) P s) (readWave d τ P s f)) ≤
        C / τ * ((l:ℝ)/R)^2 * (R^2 * kinetic d (thicken d r A) f) := by
  obtain ⟨C,hC,h⟩ := local_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro L l q _ τ r R J b P D u hτ hl h2 hL hr hR hP hcover hcard hdiam A f hfits
  exact (h hτ hl hL hr hP hcard hdiam A f
    (fun _ _ _ => by rw [hcover]; exact Finset.mem_univ _) _
    (keepsLow_nonVoidZone D h2 hfits hdiam)).trans_eq (by field_simp)

/-- Weighted Section 4 leakage using the same zone for all cutoff profiles. -/
theorem weighted_leakage_nonVoidZone (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L l q : ℕ} [NeZero L] {τ r R lip J b : ℝ}
      {P : Finset (Region d L)} (D : Grid d L q) {u : Sites d L → Kind},
    0 < τ → 1 ≤ l → 2*l ≤ q → 20 * (2*l + 2) ≤ L → (loopLen d.toNat (2*l) : ℝ) ≤ r →
    0 < R → 0 ≤ lip → (P : Set (Region d L)).PairwiseDisjoint id → P.biUnion id = Finset.univ →
    (∀ B ∈ P, l ^ d.toNat ≤ B.card) →
    (∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, torusMaxDist x y ≤ 2*l) →
    ∀ (A : Region d L) (ϕ : Sites d L → ℝ) (f : Wave d L),
    (∀ x, ϕ x ≠ 0 → x ∈ A) →
    (∀ x y, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip) →
    (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) →
    (∑ s : ReadOutcome d L τ P, ∑ x ∈ (lowInZone (nonVoidZone d L q u) P s)ᶜ,
      ϕ x ^ 2 * Exclusion.siteWt (readWave d τ P s f) x) ≤
      C / τ * ((l:ℝ)/R)^2 * weightedKinetic d R ϕ f +
      C / τ * (l:ℝ)^4 * lip^2 * occupation d (thicken d r A) f := by
  obtain ⟨C,hC,h⟩ := weighted_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro L l q _ τ r R lip J b P D u hτ hl h2 hL hr hR hlip0 hP hcover hcard hdiam
    A ϕ f hsupp hlip hfits
  exact h hτ hl hL hr hR hlip0 hP hcard hdiam A ϕ f hsupp hlip
    (fun _ _ _ => by rw [hcover]; exact Finset.mem_univ _) _
    (keepsLow_nonVoidZone D h2 hfits hdiam)

end WeakExchange.Reading
