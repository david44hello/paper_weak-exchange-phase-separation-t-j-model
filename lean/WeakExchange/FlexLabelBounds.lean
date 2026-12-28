-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.LabelBounds to smooth readings on rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexLabelLocal
public import WeakExchange.LabelBounds
import Mathlib

/-! # Uniform trace budgets in the five-cube -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open WeakExchange.Outside
open scoped BigOperators Matrix ComplexOrder

section
variable [Mesh] {d : Dim} {L q l : ℕ} [NeZero L]

lemma cubeOcc_loss_le (D : Grid d L q) {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    {a : Sites d L} (ha : a ∈ corners d L q)
    (v : Sites d L) (Ω : Region d L) (φ : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) :
    let p := rawPair d L l v φ ω
    let t := truncPair d L l v Ω φ ω
    rhoStarConst d * ((q : ℝ) / R) ^ d.toNat *
      (Absorb.cubeOcc p D R a - Absorb.cubeOcc t D R a) ≤
      p.localTrace (lossRegion d L q R w a \ Ω) := by
  intro p t
  rw [← (cubeOcc_mask (l := l) D hR ha v Ω φ ω).2, weightedTrace_mask v Ω φ ω _ (D.range a ha),
    scalePair_localTrace]
  let B := lossRegion d L q R w a
  let m (x : Sites d L) := ∑ i : Fin 2, (p.Γ (x,i) (x,i)).re
  have hs (x) (hx : D.χ a x ≠ 0) : x ∈ B := by
    obtain ⟨y,hy,hxy⟩ := D.support a ha x hx
    have hc := siteCorner_mem_corners D.positive x
    have hxc := mem_cube_siteCorner D.positive x
    have hca := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1) D.positive D.divides
      hc ha hxc hy (by omega)
    exact Crude.self_subset_thicken (by positivity) _ (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_filter.mpr ⟨hc,by simpa using hca⟩,hxc⟩)
  calc
    _ = ∑ x ∈ B \ Ω, D.χ a x ^ 2 * m x := by
      symm
      refine Finset.sum_subset (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2) ?_
      intro x hx hnot
      have : D.χ a x = 0 := by_contra fun hn =>
        hnot (Finset.mem_sdiff.mpr ⟨hs x hn, Finset.mem_compl.mp hx⟩)
      simp [this]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Absorb.site_diag_nonneg p x) ?_
      have h := D.range a ha x
      nlinarith [h.1,h.2]

end

/-- Simultaneous loss estimates at all corners of every unit leaf below the hot threshold. -/
theorem traceLoss_budget (d : Dim) :
    ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 1 ≤ R₀ ∧
    ∀ [Mesh] {L q l N M : ℕ} [NeZero L] [NeZero N] (D : Grid d L q)
      {R w τ J b C₂ : ℝ} {u : Sites d L → Kind} {f : Wave d L},
      D.allowed J b M u f → nsq f = 1 → 2 ≤ N → 1 ≤ l → 2 * l ≤ q → 20 * (2 * l + 2) ≤ L →
      0 < τ → R₀ ≤ R → 1 ≤ (q : ℝ) / R → 21 * w * R + (loopLen d.toNat (2*l) : ℝ) ≤ q →
      ∀ (π : Law (Sites d L)) (a : Sites d L), a ∈ corners d L q →
      Absorb.cubeKinetic d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
      let Z := nonVoidZone d L q u
      labelMean d L l τ π Z f (traceLoss d L l τ Z f (lossRegion d L q R w a)) ≤
        lossCoeff d C C₀ C₂ R τ l N * ((q : ℝ) / R) ^ d.toNat := by
  obtain ⟨C,hC,hmean⟩ := mean_traceLoss d
  obtain ⟨C₀,R₀,hC₀,hR₀,hvol⟩ := five_volume d
  refine ⟨C,C₀,R₀,hC,hC₀,hR₀,?_⟩
  intro _ L q l N M _ _ D R w τ J b C₂ u f hf hunit hN hl h2 hL hτ hR hs hscale π a ha hk Z
  have hr : 0 < R := by linarith
  refine (hmean D hf hN hl h2 hL hτ hr hscale π a ha).trans ?_
  have hv := hvol D (by omega) hR hs ha f
  rw [hunit, mul_one] at hk hv
  refine (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
    (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
      (add_le_add hk le_rfl) (by positivity))) (by positivity))).trans ?_
  unfold lossCoeff
  exact le_of_eq (by ring)

end WeakExchange.Flex
