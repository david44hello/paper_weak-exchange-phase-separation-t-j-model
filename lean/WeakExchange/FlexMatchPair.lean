-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexRaw
public import WeakExchange.TypesSpin
import Mathlib

/-! # Matching the normalized one-body density for a single-component wave -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- Use the Hermitian factor selected in `pauliPair`, preserving the density and spinors. -/
def fullFactor (p : Pair d L) : Pair d L where
  Ω := p.Ω
  χ := p.χ
  unit := p.unit
  F := Classical.choose (posSemidef_exists_herm_sqrt' p.positive)
  cap := by
    have h := Classical.choose_spec (posSemidef_exists_herm_sqrt' p.positive)
    rw [h.1, h.2]
    exact p.cap

@[simp] lemma fullFactor_Γ (p : Pair d L) : (fullFactor p).Γ = p.Γ := by
  have h := Classical.choose_spec (posSemidef_exists_herm_sqrt' p.positive)
  unfold Pair.Γ fullFactor
  dsimp only
  rw [h.1, h.2]
  rfl

lemma fullFactor_eq_pauliPair (p : Pair d L) (s : SignRule (Sites d L))
    (E : Region d L) (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    {α : Type*} [Fintype α] (F : α → Finset (Sites d L) → ℂ)
    (hE : p.Ω = E) (hc : p.χ = χ) (hΓ : p.Γ = normHoleGamma s E χ F) :
    fullFactor p = pauliPair s E χ hχ F := by
  subst E χ
  have hm : (⟨p.Γ, p.positive⟩ : {A : Kernel d L // A.PosSemidef}) =
      ⟨_, normHoleGamma_posSemidef s p.Ω p.χ F⟩ := Subtype.ext hΓ
  have hf := congrArg (fun A : {A : Kernel d L // A.PosSemidef} =>
    Classical.choose (posSemidef_exists_herm_sqrt' A.2)) hm
  unfold fullFactor pauliPair
  congr 1

/-- A test which cannot distinguish different square factors of the same density. -/
def FactorInvariant (Φ : Pair d L → ℝ) : Prop :=
  ∀ p q : Pair d L, p.Ω = q.Ω → p.χ = q.χ → p.Γ = q.Γ → Φ p = Φ q

lemma FactorInvariant.fullFactor_eq {Φ : Pair d L → ℝ} (h : FactorInvariant Φ) (p : Pair d L) :
    Φ (fullFactor p) = Φ p :=
  h _ _ rfl rfl (fullFactor_Γ p)

section
variable [Mesh]

lemma spinLabelWeight_eq_holeWeight (v : Sites d L) (g : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) (F : Unit → Finset (Sites d L) → ℂ)
    (hF : labelAmp d L l v g ω = F ()) :
    spinLabelWeight d L l v g ω = holeWeight F := by
  simp [spinLabelWeight, holeWeight, hF]

/-- The square of the wave normalization gives the coefficient of the unnormalized
density. This also covers the zero-weight convention in both definitions. -/
theorem rawDensityMatrix_eq_normHoleGamma (v : Sites d L) (g : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) (F : Unit → Finset (Sites d L) → ℂ)
    (hF : labelAmp d L l v g ω = F ()) :
    rawDensityMatrix d L l v g ω =
      normHoleGamma (stdSign _) Finset.univ (labelSpinor d L l v ω) F := by
  have hw := spinLabelWeight_eq_holeWeight v g ω F hF
  by_cases h : holeWeight F = 0
  · ext p q
    simp [rawDensityMatrix, normOneHoleAmp, hw, h, normHoleGamma]
  have hs : (((1 / Real.sqrt (holeWeight F) : ℝ) : ℂ)) ^ 2 =
      ((holeWeight F)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (holeWeight_nonneg F), one_pow, one_div]
  ext p q
  simp only [rawDensityMatrix, Matrix.of_apply, normOneHoleAmp, hw, h, ↓reduceIte,
    hF, normHoleGamma, Matrix.smul_apply, smul_eq_mul, unnormHoleGamma, Finset.mem_univ,
    and_self, Fintype.sum_unique, Complex.star_def, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← hs]
  ring

theorem fullFactor_rawPair (v : Sites d L) (g : TJConf (Sites d L) → ℂ)
    (ω : Sites d L → Label (Sites d L)) (F : Unit → Finset (Sites d L) → ℂ)
    (χ : Sites d L → Spinor) (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1)
    (hF : labelAmp d L l v g ω = F ()) (hc : labelSpinor d L l v ω = χ) :
    fullFactor (rawPair d L l v g ω) = pauliPair (stdSign _) Finset.univ χ hχ F := by
  apply fullFactor_eq_pauliPair _ _ _ _ _ _ rfl hc
  rw [rawPair_Γ, rawPair_Ω, rawDensityMatrix_eq_normHoleGamma v g ω F hF, hc]

end
end WeakExchange.Flex
