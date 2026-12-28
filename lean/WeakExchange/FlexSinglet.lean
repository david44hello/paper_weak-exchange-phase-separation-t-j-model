-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted the SpinRead commutation argument to preserve the cell observable itself.
module

public import WeakExchange.FlexMesh
public import WeakExchange.SpinRead
import Mathlib

/-! # Exact exchange and vacancy estimates for smooth readings on disjoint cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.Reading
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace Matrix

variable {L : ℕ} [NeZero L] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (d : Dim) {τ : ℝ} {P : Finset (Finset (Sites d L))}

/-- The measured cell observable commutes with the full product, including
its own spectral factor. -/
lemma cellExMat_commute_readConfMat
    (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id) (D : ↥P)
    (s : ReadOutcome d L τ P) :
    Commute (cellExMat (torusGraph d.toNat L) D.val) (readConfMat d L τ P s) := by
  let G := torusGraph d.toNat L
  let A := cellExMat G D.val
  unfold readConfMat
  rw [dite_eq_left hP]
  refine P.noncommProd_induction _ _ (fun M => Commute A M)
    (fun _ _ h₁ h₂ => h₁.mul_right h₂) (Commute.one_right _) ?_
  intro E hE
  let B := cellExMat G E
  have hc : Commute A B := by
    by_cases he : D.val = E
    · subst E
      exact Commute.refl _
    · exact cellExMat_commute_of_disjoint G (hP D.property hE he)
  have hm : Commute (A.map Complex.ofReal) (B.map Complex.ofReal) := by
    rw [commute_iff_eq, ← map_ofReal_mul, ← map_ofReal_mul, hc.eq]
  have h := (hm.symm.cfc_real (torusReadTheta τ (extendWindow s E))).symm
  rw [← realCfc_map_ofReal _ (cellExMat_isSymm G E), commute_iff_eq,
    ← map_ofReal_mul, ← map_ofReal_mul] at h
  rw [commute_iff_eq]
  ext i j
  exact Complex.ofReal_injective (by simpa [A,B,G] using congrFun (congrFun h i) j)

/-- Polarization of the wave norm identity, valid for arbitrary auxiliary spaces. -/
lemma sum_readWave_inner (hτ : 0 < τ)
    (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (f g : TJConf (Sites d L) → H) :
    (∑ s : ReadOutcome d L τ P, ∑ η, ⟪readWave d τ P s f η, readWave d τ P s g η⟫_ℝ) =
      ∑ η, ⟪f η, g η⟫_ℝ := by
  have add (s : ReadOutcome d L τ P) :
      readWave d τ P s (f + g) = readWave d τ P s f + readWave d τ P s g := by
    funext η
    simp only [readWave, realMatAct, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have pol (a b : TJConf (Sites d L) → H) :
      nsq (a+b) = nsq a + 2 * (∑ η, ⟪a η, b η⟫_ℝ) + nsq b := by
    simp only [nsq, Pi.add_apply, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h := lemma_8_2_wave_nsq_eq d hτ hP (f+g)
  simp only [add, pol, Finset.sum_add_distrib, ← Finset.mul_sum,
    lemma_8_2_wave_nsq_eq d hτ hP] at h
  linarith only [h]

/-- Conservation for any matrix commuting with all outcomes. -/
theorem sum_readWave_qf (hτ : 0 < τ)
    (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (A : Matrix (TJConf (Sites d L)) (TJConf (Sites d L)) ℝ)
    (hc : ∀ s : ReadOutcome d L τ P, Commute A (readConfMat d L τ P s))
    (f : TJConf (Sites d L) → H) :
    (∑ s : ReadOutcome d L τ P, qf A (readWave d τ P s f)) = qf A f := by
  have form (g : TJConf (Sites d L) → H) :
      qf A g = ∑ η, ⟪g η, realMatAct A g η⟫_ℝ := by
    simp only [qf, realMatAct, inner_sum, real_inner_smul_right]
  have action (s : ReadOutcome d L τ P) :
      realMatAct A (readWave d τ P s f) = readWave d τ P s (realMatAct A f) := by
    unfold readWave
    rw [realMatAct_mul, realMatAct_mul, (hc s).eq]
  simp only [form, action]
  exact sum_readWave_inner d hτ hP f (realMatAct A f)

/-- Exact mean exchange on any one measured cell. -/
theorem sum_readWave_singlets (hτ : 0 < τ)
    (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id) (D : ↥P)
    (f : TJConf (Sites d L) → H) :
    (∑ s : ReadOutcome d L τ P, singlets d D.val (readWave d τ P s f)) =
      singlets d D.val f := by
  by_cases he : D.val = ∅
  · simp [he, singlets, bonds]
  have hD : 0 < (D.val.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  have h := sum_readWave_qf d hτ hP _ (cellExMat_commute_readConfMat d hP D) f
  simp only [qf_cellExMat_torus_eq_singlets, ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (inv_ne_zero hD.ne') h

variable {d}

/-- Project onto configurations in which x is a hole. -/
def vacancyWave (x : Sites d L) (f : TJConf (Sites d L) → H) : TJConf (Sites d L) → H :=
  labelState f (fun X => if x ∈ X then 1 else 0)

lemma vacancyWave_apply (x : Sites d L) (f : TJConf (Sites d L) → H)
    (η : TJConf (Sites d L)) :
    vacancyWave x f η = if η x = none then f η else 0 := by
  simp only [vacancyWave, labelState, weigh, Function.comp_apply, Localize.mem_holes]
  split <;> simp

lemma nsq_vacancyWave (x : Sites d L) (f : TJConf (Sites d L) → H) :
    nsq (vacancyWave x f) = Exclusion.siteWt f x := by
  unfold nsq Exclusion.siteWt
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [vacancyWave_apply]
  split <;> simp

lemma readWave_vacancyWave (s : ReadOutcome d L τ P)
    (x : Sites d L) (f : TJConf (Sites d L) → H) :
    readWave d τ P s (vacancyWave x f) = vacancyWave x (readWave d τ P s f) :=
  readWave_labelState d τ P s f _

/-- Expand the vacancy projection into conditional singlet energies on ordered bonds. -/
theorem singlets_vacancyWave (D : Finset (Sites d L)) (x : Sites d L)
    (f : TJConf (Sites d L) → H) :
    singlets d D (vacancyWave x f) =
      (∑ e ∈ bonds d L D, singletIn e.1 e.2 (fun η => η x = none) f) / 2 := by
  unfold singlets
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Crossover.qf_singletMat]
  unfold Crossover.sngl singletIn
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η e.1 ≠ none ∧ η e.2 ≠ none
  · have he : swapAt e.1 e.2 η x = none ↔ η x = none := by
      rw [← Localize.mem_holes, ← Localize.mem_holes, Crossover.holes_swapAt h.1 h.2]
    by_cases hx : η x = none <;> simp [vacancyWave_apply, he, h, hx]
  · rw [ite_eq_right h, ite_eq_right (fun he => h he.2)]

variable (d)

/-- A high reading at a site is paid for by the input exchange with a vacancy there. -/
theorem tau_mul_sum_high_siteWt_le (hτ : 0 < τ)
    (hP : (P : Set (Finset (Sites d L))).PairwiseDisjoint id)
    (D : ↥P) (x : Sites d L) (hx : x ∈ D.val) (f : TJConf (Sites d L) → H) :
    τ * (∑ s : ReadOutcome d L τ P,
      if isLowWindow (s D) = false then Exclusion.siteWt (readWave d τ P s f) x else 0) ≤
        singlets d D.val (vacancyWave x f) / (D.val.card : ℝ) := by
  have hD : 0 < (D.val.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)
  rw [le_div_iff₀ hD, ← sum_readWave_singlets d hτ hP D (vacancyWave x f),
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with hs
  · have h := readWave_tau_le_singlets d hτ hP s D hs (vacancyWave x f)
    rw [readWave_vacancyWave, nsq_vacancyWave] at h
    rw [readWave_vacancyWave, mul_right_comm]
    exact h
  · rw [mul_zero, zero_mul]
    unfold singlets
    refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (by norm_num)
    rw [Crossover.qf_singletMat]
    exact Crossover.sngl_nonneg ..

end WeakExchange.Reading
