-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleMeanShells
public import WeakExchange.AngleMeanSurfaceProb
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.AngleMean

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Whitney
open scoped BigOperators

/-! ## Section 1: Lemma 10.2 (`g:lem:angles`) mean angle estimate for actual exterior labels -/

section MainLemma102

variable {d : Dim} {L : ℕ} [NeZero L]
variable {Ω Rd ι κ : Type} [Fintype Ω] [Fintype Rd] [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit universal constant `C_ang` in Lemma 10.2 (`g:lem:angles`) for actual exterior
labels, depending only on the dimension `d`, the surface geometry constant `C_geo`, and the
Whitney parameter `ς` (independent of `C_read`, `ζ`, `s₁`, `R`, `l`, `kc`, `L`, `Y`, `f₀`, `π`). -/
def angleMeanConst (d : Dim) (C_geo ς : ℝ) : ℝ :=
  smallScaleAngleConst d C_geo ς + largeScaleAngleConst d C_geo ς

lemma angleMeanConst_nonneg (d : Dim) {C_geo ς : ℝ} (hCg : 0 ≤ C_geo) (hς : 0 < ς) :
    0 ≤ angleMeanConst d C_geo ς :=
  add_nonneg (smallScaleAngleConst_nonneg d hCg hς) (largeScaleAngleConst_nonneg d hCg hς)

/-- **Lemma 10.2 (`g:lem:angles`, mean angle estimate for actual exterior labels)**:
On the one-step enlarged near-surface layer
`E₁(ω) = Crude.crudeLayer d (I ω) (thicken d 1 Y) (4 * ζ * R + 1)` required by
`Crude.CrudeSectionInputs.angles_mean_le`, summing `extAngleEnsemble` over all bonds in `E₁(ω)`
and all exchange readings `s : Rd` and averaging over the random surface/cell-partition law `π`
is bounded by
`(angleMeanConst d C_geo ς / s₁) * (ζ * (k_{Y^*} + (1 + C_read) n_{Y^*} / l^{2d}) + (log R / (R l)) * (n_{Y^*} / l^d + l² (k_{Y^*} + (1 + C_read) n_{Y^*} / l^{2d})))`,
where `Y^* = thicken d (ζ * R) Y`. -/
theorem lemma_10_2_actual_labels
    (π : Law Ω) (I : Ω → Region d L)
    (cell : Ω → Sites d L → ι) (A : Ω → Finset ι)
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    {C_geo C_read ς ζ s₁ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hs₁ : 0 < s₁)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hL_dvd : 2 ^ kc ∣ L)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hlR : Crude.sigmaRadius d * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (hL_l : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (Y : Region d L)
    (hpart : ∀ ω, 0 < π.weight ω →
      (∀ x ∈ (I ω)ᶜ, cell ω x ∈ A ω) ∧ Wall.IsCellPartition d l (cell ω) (A ω))
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : AngleSurfaceCellLaw d π I (fun ω x y => cell ω x ≠ cell ω y) C_geo s₁ R l)
    (hread : Crude.ReadingDecomp d π f₀ fRead C_read l) :
    let E₁ (ω : Ω) := Crude.crudeLayer d (I ω) (thicken d 1 Y) (4 * ζ * R + 1)
    let Ystar := thicken d (ζ * R) Y
    π.mean (fun ω => ∑ s : Rd, ∑ e ∈ bonds d L (E₁ ω),
        extAngleEnsemble J (I ω)ᶜ ς kc (cell ω) (A ω) (fRead ω s) e.1 e.2) ≤
      (angleMeanConst d C_geo ς / s₁) *
        (ζ * (kinetic d Ystar f₀ +
            (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) := by
  intro E₁ Ystar
  have hς₁₆ : ς ≤ 1 / 16 := by
    have hd2 : (2 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast Crude.dim_two_le_toNat d
    nlinarith [hς_shell]
  have hζR4 : 4 ≤ ζ * R := by
    have hsig_nn : 0 ≤ Crude.sigmaRadius d * (l : ℝ) :=
      mul_nonneg (Crude.sigmaRadius_pos d).le (Nat.cast_nonneg l)
    linarith only [hsig_nn, hlR]
  have hchain := Crude.crude_thicken_chain_subset (d := d) (C_path := 1)
    hς₀.le zero_le_one (by linarith only [hς₁₆]) hlR Y
  dsimp only at hchain
  rw [one_mul] at hchain
  rcases hchain with ⟨_, hZ₁_sub, hbig_Y1, hZ₀_Z₁, hZ₁_Ystar, hbig_Z₀, _⟩
  have hZ₀_sub : thicken d (ς * ζ * R + 1) Y ⊆ Ystar := hZ₀_Z₁.trans hZ₁_Ystar
  let Z₁ := thicken d 1 Y
  let Z₀ := thicken d (ς * ζ * R + 1) Y
  let C_u : ℝ := 16 * 32 ^ d.toNat
  let C_h : ℝ := (2 * (d.toNat : ℝ)) * (2 : ℝ) ^ (2 + 2 * d.toNat) * C_u
  let smallPart (ω : Ω) (s : Rd) : ℝ :=
    C_u *
      (∑ e ∈ bonds d L Z₁,
        (if e.1 ∈ (I ω)ᶜ ∧ e.2 ∈ (I ω)ᶜ ∧ cell ω e.1 ≠ cell ω e.2 ∧
            Whitney.torusDist (I ω) e.1 ∈ Finset.Icc 1 ⌊9 / ς⌋₊ then (1 : ℝ) else 0) *
          (32 * (Exclusion.siteWt (fRead ω s) e.1 / (l : ℝ) ^ d.toNat) +
            328 * Crude.sigmaAt d l e.1 (fRead ω s))) +
    C_h *
      (∑ x' ∈ Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R),
        (if 7 * whitneyScale ς kc (I ω) x' ≤ 2 * (l : ℝ) ∧
            16 ≤ Whitney.torusDist (I ω) x' ∧
            ⌊7 * whitneyScale ς kc (I ω) x'⌋₊ + 2 ≤ Whitney.torusDist (I ω) x' then
          (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
            ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
              ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
                (if cell ω z ≠ cell ω z' then (1 : ℝ) else 0)
         else 0) *
          (32 * (Exclusion.siteWt (fRead ω s) x' / (l : ℝ) ^ d.toNat) +
            328 * Crude.sigmaAt d l x' (fRead ω s)))
  let largePart (ω : Ω) (s : Rd) : ℝ :=
    C_h *
      (∑ x' ∈ (Crude.crudeLayer d (I ω) Z₀ (5 * ζ * R)).filter
          (fun x' => 2 * (l : ℝ) < 7 * whitneyScale ς kc (I ω) x'),
        (1 / (whitneyScale ς kc (I ω) x') ^ (2 + 2 * d.toNat)) *
          ∑ z ∈ (I ω)ᶜ.filter (fun z => torusMaxDist x' z ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
            ∑ z' ∈ (I ω)ᶜ.filter (fun z' => torusMaxDist x' z' ≤ ⌊7 * whitneyScale ς kc (I ω) x'⌋₊),
              cellPairPrice d l (cell ω) (fRead ω s) x' z z')
  have hpt : ∀ ω, 0 < π.weight ω →
      (∑ s : Rd, ∑ e ∈ bonds d L (E₁ ω),
        extAngleEnsemble J (I ω)ᶜ ς kc (cell ω) (A ω) (fRead ω s) e.1 e.2) ≤
      (∑ s : Rd, smallPart ω s) + (∑ s : Rd, largePart ω s) := by
    intro ω hω
    obtain ⟨hEA, hp⟩ := hpart ω hω
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ =>
      extAngleEnsemble_three_regime_le J hς₀ hς₁₆ hL_dvd (by omega : 2 ≤ l) hζR4
        hkc_lo hkc_hi (I ω) Y hEA hp (fRead ω s)
  refine (π.mean_le hpt).trans ?_
  rw [π.mean_add]
  have hsmall := mean_smallScale_terms_le π I cell hς₀ hs₁ hζ₀ hζ₁ hR (by omega : 2 ≤ l)
    hkc_hi hL_l hZ₁_sub hbig_Y1 hZ₀_sub hbig_Z₀ hgeo hread
  have hlarge := mean_largeScale_terms_le π I cell A hς₀ hς_shell hs₁ hζ₀ hζ₁ hR hl hζR4
    hkc_lo hkc_hi hL_l hL_ζR Y hpart hgeo.toSurfaceCellLaw hread
  refine (add_le_add hsmall hlarge).trans ?_
  have hCg : 0 ≤ C_geo := hgeo.C_geo_nonneg
  have hCr : 0 ≤ C_read := hread.C_read_nonneg
  have hCs_nn := smallScaleAngleConst_nonneg d hCg hς₀
  have hCl_nn := largeScaleAngleConst_nonneg d hCg hς₀
  have hK_nn := Crude.kinetic_nonneg d Ystar f₀
  have hO_nn := Crude.occupation_nonneg d Ystar f₀
  have hlog_nn := Real.log_nonneg (show (1 : ℝ) ≤ R by linarith)
  set E_zeta := ζ * (kinetic d Ystar f₀ +
    (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat)))
  set E_log_occ := (Real.log R / (R * (l : ℝ))) * (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat)
  set E_log_kin := (Real.log R / (R * (l : ℝ))) *
    ((l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
      (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))
  have hEz_nn : 0 ≤ E_zeta := by dsimp only [E_zeta]; positivity
  have hElo_nn : 0 ≤ E_log_occ := by dsimp only [E_log_occ]; positivity
  have hElk_nn : 0 ≤ E_log_kin := by dsimp only [E_log_kin]; positivity
  have hrew_lhs :
      (smallScaleAngleConst d C_geo ς / s₁) *
          ((Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) +
        (largeScaleAngleConst d C_geo ς / s₁) *
          (ζ * (kinetic d Ystar f₀ +
              (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
            (Real.log R / (R * (l : ℝ))) *
              (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat)) =
      (smallScaleAngleConst d C_geo ς / s₁) * (E_log_occ + E_log_kin) +
        (largeScaleAngleConst d C_geo ς / s₁) * (E_zeta + E_log_occ) := by
    dsimp only [E_zeta, E_log_occ, E_log_kin]; ring
  have hrew_rhs :
      (angleMeanConst d C_geo ς / s₁) *
        (ζ * (kinetic d Ystar f₀ +
            (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) =
      ((smallScaleAngleConst d C_geo ς + largeScaleAngleConst d C_geo ς) / s₁) *
        (E_zeta + E_log_occ + E_log_kin) := by
    unfold angleMeanConst
    dsimp only [E_zeta, E_log_occ, E_log_kin]; ring
  rw [hrew_lhs, hrew_rhs]
  have hdiff :
      ((smallScaleAngleConst d C_geo ς + largeScaleAngleConst d C_geo ς) / s₁) *
          (E_zeta + E_log_occ + E_log_kin) -
        ((smallScaleAngleConst d C_geo ς / s₁) * (E_log_occ + E_log_kin) +
          (largeScaleAngleConst d C_geo ς / s₁) * (E_zeta + E_log_occ)) =
      (smallScaleAngleConst d C_geo ς / s₁) * E_zeta +
        (largeScaleAngleConst d C_geo ς / s₁) * E_log_kin := by ring
  rw [← sub_nonneg, hdiff]
  positivity

/-- Oriented near-surface bond form of Lemma 10.2 (`nearSurfaceBonds d L (I ω) Y (4 * ζ * R)`),
matching term `(i)` of Section 11 directly. -/
theorem lemma_10_2_nearSurfaceBonds_actual_labels
    (π : Law Ω) (I : Ω → Region d L)
    (cell : Ω → Sites d L → ι) (A : Ω → Finset ι)
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    {C_geo C_read ς ζ s₁ R : ℝ} {kc l : ℕ}
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hs₁ : 0 < s₁)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hL_dvd : 2 ^ kc ∣ L)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hlR : Crude.sigmaRadius d * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (hL_l : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (Y : Region d L)
    (hpart : ∀ ω, 0 < π.weight ω →
      (∀ x ∈ (I ω)ᶜ, cell ω x ∈ A ω) ∧ Wall.IsCellPartition d l (cell ω) (A ω))
    {f₀ : TJConf (Sites d L) → H} {fRead : Ω → Rd → TJConf (Sites d L) → H}
    (hgeo : AngleSurfaceCellLaw d π I (fun ω x y => cell ω x ≠ cell ω y) C_geo s₁ R l)
    (hread : Crude.ReadingDecomp d π f₀ fRead C_read l) :
    let Ystar := thicken d (ζ * R) Y
    π.mean (fun ω => ∑ s : Rd,
        ∑ e ∈ Crude.nearSurfaceBonds d L (I ω) Y (4 * ζ * R),
          extAngleEnsemble J (I ω)ᶜ ς kc (cell ω) (A ω) (fRead ω s) e.1 e.2) ≤
      (angleMeanConst d C_geo ς / s₁) *
        (ζ * (kinetic d Ystar f₀ +
            (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) := by
  refine (π.mean_le fun ω _ => Finset.sum_le_sum fun s _ =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Crude.nearSurfaceBonds_subset_bonds_crudeLayer (I ω) Y (4 * ζ * R))
      fun e _ _ => extAngleEnsemble_nonneg J (I ω)ᶜ ς kc (cell ω) (A ω) (fRead ω s) e.1 e.2).trans ?_
  exact lemma_10_2_actual_labels π I cell A J hς₀ hς_shell hs₁ hζ₀ hζ₁ hR hl hL_dvd
    hkc_lo hkc_hi hlR hL_l hL_ζR Y hpart hgeo hread

end MainLemma102

/-! ## Section 2: Unconditional specializations to the Section 8.1 random surfaces `I` and `I'` -/

section ConcreteSection8Surfaces

variable {d : Dim} {L q m l h T : ℕ} [NeZero L]
variable {Rd κ : Type} [Fintype Rd] [Fintype κ]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma snappedSurface_mem_extCells_iff (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ω : Geometry.PartSample d.toNat L m l)
    (x : Sites d L) :
    let I := Geometry.snappedSurface m l O v ω
    partCellMap d hp ω x ∈ Iᶜ.image (partCellMap d hp ω) ↔ x ∈ Iᶜ := by
  intro I
  obtain ⟨hmem, hsub⟩ := snappedSurface_extCells_subset hp O v ω
  exact ⟨fun hA => hsub _ hA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩),
    fun hx => hmem x hx⟩

/-- **Unconditional Lemma 10.2 on the concrete Section 8.1 primary snapped surface `I`**
(`Geometry.snappedSurface`) and random cell partition `partCellMap d hp`, under any
bounded-density shift law `hw` (including uniform shifts and the Section 4.4 quartic shift law). -/
theorem lemma_10_2_snappedSurface
    (hp : Geometry.ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : Geometry.PlaneGrid d.toNat L} (hgap : G.HasMinGap h)
    (hqh : q ≤ 2 * h) (hlq : 8 * l ≤ q)
    {O : Region d L} (hO : G.IsBoxUnion O)
    {M C_read ς ζ s₁ R : ℝ} {kc : ℕ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights)
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hs₁ : 0 < s₁) (hq_lo : s₁ * R ≤ (q : ℝ))
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hL_dvd : 2 ^ kc ∣ L)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hlR : Crude.sigmaRadius d * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (hL_l : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (Y : Region d L)
    {f₀ : TJConf (Sites d L) → H}
    {fRead : Geometry.SurfaceSample d.toNat L q m l → Rd → TJConf (Sites d L) → H}
    (hread : Crude.ReadingDecomp d (surfaceSampleLaw (L := L) (m := m) (l := l) hw)
      f₀ fRead C_read l) :
    let π := surfaceSampleLaw (L := L) (m := m) (l := l) hw
    let I := fun s : Geometry.SurfaceSample d.toNat L q m l =>
      Geometry.snappedSurface m l O (Geometry.shiftToSite s.1) s.2
    let cell := fun s : Geometry.SurfaceSample d.toNat L q m l => partCellMap d hp s.2
    let A := fun s => (I s)ᶜ.image (cell s)
    let C_geo := 1024 * (d.toNat : ℝ) * M / 11
    let E₁ (s : Geometry.SurfaceSample d.toNat L q m l) :=
      Crude.crudeLayer d (I s) (thicken d 1 Y) (4 * ζ * R + 1)
    let Ystar := thicken d (ζ * R) Y
    π.mean (fun s => ∑ rd : Rd, ∑ e ∈ bonds d L (E₁ s),
        extAngleEnsemble J (I s)ᶜ ς kc (cell s) (A s) (fRead s rd) e.1 e.2) ≤
      (angleMeanConst d C_geo ς / s₁) *
        (ζ * (kinetic d Ystar f₀ +
            (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) := by
  have hR_pos : 0 < R := by linarith
  exact lemma_10_2_actual_labels
    (surfaceSampleLaw (L := L) (m := m) (l := l) hw)
    (fun s => Geometry.snappedSurface m l O (Geometry.shiftToSite s.1) s.2)
    (fun s => partCellMap d hp s.2)
    (fun s => (Geometry.snappedSurface m l O (Geometry.shiftToSite s.1) s.2)ᶜ.image
      (partCellMap d hp s.2))
    J hς₀ hς_shell hs₁ hζ₀ hζ₁ hR hl hL_dvd hkc_lo hkc_hi hlR hL_l hL_ζR Y
    (fun s _ => ⟨fun x hx => Finset.mem_image_of_mem _ hx, partCellMap_isCellPartition hp s.2 _⟩)
    (snappedSurface_angleSurfaceCellLaw hp hq hqL hgap hqh hlq hO hw hs₁ hR_pos hq_lo)
    hread

/-- **Unconditional Lemma 10.2 on the concrete Section 8.1 shifted second surface `I'`**
(`Geometry.secondSurface`) and random cell partition `partCellMap d hp`. -/
theorem lemma_10_2_secondSurface
    (hp : Geometry.ValidCellParams L m l) (hq : 0 < q) (hqL : q ≤ L)
    {G : Geometry.PlaneGrid d.toNat L} (hgap : G.HasMinGap h)
    (hqh : q ≤ 2 * h) (hlT : l ≤ T) (hTq : 16 * T ≤ q)
    {O : Region d L} (hO : G.IsBoxUnion O)
    {M C_read ς ζ s₁ R : ℝ} {kc : ℕ} {weights : Fin d.toNat → Fin q → ℝ}
    (hw : Geometry.IsBoundedShiftLaw d.toNat q M weights)
    (J : H →ₗᵢ[ℝ] EuclideanSpace ℂ κ)
    (hς₀ : 0 < ς)
    (hς_shell : ((24 * (d.toNat : ℝ) + 4) * 21 + 2) * ς ≤ 1 / 4)
    (hs₁ : 0 < s₁) (hq_lo : s₁ * R ≤ (q : ℝ))
    (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hR : 3 ≤ R) (hl : 4 ≤ l)
    (hL_dvd : 2 ^ kc ∣ L)
    (hkc_lo : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hkc_hi : ς * ζ * R < ((2 ^ (kc + 1) : ℕ) : ℝ))
    (hlR : Crude.sigmaRadius d * (l : ℝ) + 2 ≤ (1 / 2) * ζ * R)
    (hL_l : 96 * (d.toNat * l) + 8 * l + 6 < L)
    (hL_ζR : (1 / 4 : ℝ) * (ζ * R) + 6 < (L : ℝ))
    (Y : Region d L)
    {f₀ : TJConf (Sites d L) → H}
    {fRead : Geometry.SurfaceSample d.toNat L q m l → Rd → TJConf (Sites d L) → H}
    (hread : Crude.ReadingDecomp d (surfaceSampleLaw (L := L) (m := m) (l := l) hw)
      f₀ fRead C_read l) :
    let π := surfaceSampleLaw (L := L) (m := m) (l := l) hw
    let I' := fun s : Geometry.SurfaceSample d.toNat L q m l =>
      Geometry.secondSurface m l T O (Geometry.shiftToSite s.1) s.2
    let cell := fun s : Geometry.SurfaceSample d.toNat L q m l => partCellMap d hp s.2
    let A := fun s => (I' s)ᶜ.image (cell s)
    let C_geo := 2048 * (d.toNat : ℝ) * M / 11
    let E₁ (s : Geometry.SurfaceSample d.toNat L q m l) :=
      Crude.crudeLayer d (I' s) (thicken d 1 Y) (4 * ζ * R + 1)
    let Ystar := thicken d (ζ * R) Y
    π.mean (fun s => ∑ rd : Rd, ∑ e ∈ bonds d L (E₁ s),
        extAngleEnsemble J (I' s)ᶜ ς kc (cell s) (A s) (fRead s rd) e.1 e.2) ≤
      (angleMeanConst d C_geo ς / s₁) *
        (ζ * (kinetic d Ystar f₀ +
            (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))) +
          (Real.log R / (R * (l : ℝ))) *
            (occupation d Ystar f₀ / (l : ℝ) ^ d.toNat +
              (l : ℝ) ^ 2 * (kinetic d Ystar f₀ +
                (1 + C_read) * (occupation d Ystar f₀ / (l : ℝ) ^ (2 * d.toNat))))) := by
  have hR_pos : 0 < R := by linarith
  exact lemma_10_2_actual_labels
    (surfaceSampleLaw (L := L) (m := m) (l := l) hw)
    (fun s => Geometry.secondSurface m l T O (Geometry.shiftToSite s.1) s.2)
    (fun s => partCellMap d hp s.2)
    (fun s => (Geometry.secondSurface m l T O (Geometry.shiftToSite s.1) s.2)ᶜ.image
      (partCellMap d hp s.2))
    J hς₀ hς_shell hs₁ hζ₀ hζ₁ hR hl hL_dvd hkc_lo hkc_hi hlR hL_l hL_ζR Y
    (fun s _ => ⟨fun x hx => Finset.mem_image_of_mem _ hx, partCellMap_isCellPartition hp s.2 _⟩)
    (secondSurface_angleSurfaceCellLaw hp hq hqL hgap hqh hlT hTq hO hw hs₁ hR_pos hq_lo)
    hread

end ConcreteSection8Surfaces

end WeakExchange.AngleMean
