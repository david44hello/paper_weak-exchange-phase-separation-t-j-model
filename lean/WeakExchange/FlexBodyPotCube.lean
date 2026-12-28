-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from HubbardTexture/Body/PotCube for translated rectangular meshes.
module

public import WeakExchange.FlexMesh
public import WeakExchange.FlexBodyDefs
public import HubbardTexture.Body.Layer
import all HubbardTexture.Body.PotCube
import Mathlib

/-! # Potential on a cube around an isolated flip -/

@[expose] public section
noncomputable section

namespace WeakExchange.Flex

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

open Classical in
/-- One cube around an isolated flipped site: the potential takes one value on every layer. -/
theorem potential_cube (b : ℕ) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ [Mesh] (B κ : ℝ) (L : ℕ) [NeZero L] (l : ℕ)
    (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β M : T3 L → ℂ) (y : T3 L), 0 ≤ B → 8 * b + 4 ≤ L → 1 ≤ l → l ≤ L →
      (∀ y, Flipped l v ω y → β y = 0) → Flipped l v ω y → Isolated b l v Y ω y →
      ∑ x, (if Near b y x then ‖M x - β x‖ ^ 2 else 0) ≤ δ ^ 2 / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
          B * ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) →
      ∀ a, ∑ x, (if Near b y x then potV κ l v Y ω a x * ‖M x - β x‖ ^ 2 else 0) ≤
        16 * δ ^ 2 * ∑ x, (if Near b y x then potV κ l v Y ω a x * ‖β x‖ ^ 2 else 0) +
          C * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 *
            ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨C₁, hC₁, hlay⟩ := layer_poincare b hb
  have hb0 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨(2 * b + 1) * (C₁ + 1), by positivity, ?_⟩
  intro δ hδ hδ1 _ B κ L _ l v Y ω β M y hB hL hl hlL hβ hy hiso hM a
  have h2b : 2 * b < L := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then
    ‖β (x + ee a) - β x‖ ^ 2 else 0) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  rw [← hE] at hM ⊢
  have hcell : ∀ u ∈ box b, cellIdx l v (phi y u) = cellIdx l v y := fun u hu => (hiso _ (near_two (near_phi y hu))).1
  -- the energy in the cube
  have hbox : boxE' b (fun u => β (phi y u)) ≤ E := by
    rw [hE]
    unfold boxE'
    refine Finset.sum_le_sum fun a' _ => ?_
    have e : ∑ x, (if Near b y x ∧ Near b y (x + ee a') ∧ freeBond l v ω a' x then ‖β (x + ee a') - β x‖ ^ 2 else 0) =
        ∑ x, (if Near b y x then (if Near b y (x + ee a') ∧ freeBond l v ω a' x then ‖β (x + ee a') - β x‖ ^ 2 else 0) else 0) :=
      Finset.sum_congr rfl fun x _ => ite_and _ _ _ _
    rw [e, near_sum h2b y fun x => if Near b y (x + ee a') ∧ freeBond l v ω a' x then ‖β (x + ee a') - β x‖ ^ 2 else 0]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases h : u + ez a' ∈ box b ∧ u ≠ 0 ∧ u + ez a' ≠ 0
    · obtain ⟨h1, h2, h3⟩ := h
      have hz : (0 : Z3) ∈ box b := mem_box'.2 fun j => by simp
      have n1 : phi y u ≠ y := fun h => h2 (phi_inj h2b y hu hz (h.trans (phi_zero y).symm))
      have n2 : phi y (u + ez a') ≠ y := fun h => h3 (phi_inj h2b y h1 hz (h.trans (phi_zero y).symm))
      have i1 := hiso _ (near_two (near_phi y hu))
      have i2 := hiso _ (near_two (near_phi y h1))
      have hf : freeBond l v ω a' (phi y u) := by
        have f1 := i1.2.2 n1
        have f2 := i2.2.2 n2
        unfold Flipped at f1 f2
        rw [phi_add] at f2 i2
        refine ⟨i1.1.trans i2.1.symm, f1, ?_⟩
        rwa [i2.1, ← i1.1] at f2
      have hnear : Near b y (phi y u + ee a') := by rw [← phi_add]; exact near_phi y h1
      rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left ⟨hnear, hf⟩, ← phi_add]
    · rw [ite_eq_right h]
      split_ifs <;> positivity
  have hβ0 : β (phi y 0) = 0 := by rw [phi_zero]; exact hβ y hy
  -- the potential on the layers
  obtain ⟨V, hV⟩ : ∃ V : ℤ → ℝ, ∀ k, V k = potV κ l v Y ω a (phi y (Pi.single a k)) := ⟨_, fun _ => rfl⟩
  have hsingle : ∀ k : ℤ, |k| ≤ b → (Pi.single a k : Z3) ∈ box b := by
    intro k hk
    refine mem_box'.2 fun j => ?_
    by_cases hj : j = a
    · subst hj; rw [Pi.single_eq_same]; exact hk
    · rw [Pi.single_eq_of_ne hj]; simp
  have hVu : ∀ u ∈ box b, potV κ l v Y ω a (phi y u) = V (u a) := by
    intro u hu
    rw [hV]
    refine potV_layer κ l v Y ω a _ _ ((hcell u hu).trans (hcell _ (hsingle _ (mem_box'.1 hu a))).symm) ?_
    simp [phi]
  have hV0 : ∀ k, 0 ≤ V k := fun k => by rw [hV]; exact potV_nonneg _ _ _ _ _ _ _
  have hV1 : ∀ k, V k ≤ κ ^ 2 / (l : ℝ) ^ 2 := fun k => by rw [hV]; exact potV_le κ l hl hlL v Y ω a _
  have hmaps : ∀ u ∈ box b, u a ∈ Finset.Icc (-(b : ℤ)) b := fun u hu => Finset.mem_Icc.2 (abs_le.1 (mem_box'.1 hu a))
  rw [near_sum h2b y fun x => ‖M x - β x‖ ^ 2, near_sum h2b y fun x => ‖β x‖ ^ 2] at hM
  rw [near_sum h2b y fun x => potV κ l v Y ω a x * ‖M x - β x‖ ^ 2, near_sum h2b y fun x => potV κ l v Y ω a x * ‖β x‖ ^ 2]
  have hk : ∀ k ∈ Finset.Icc (-(b : ℤ)) b, ∑ u ∈ (box b).filter (fun u => u a = k), potV κ l v Y ω a (phi y u) *
      ‖M (phi y u) - β (phi y u)‖ ^ 2 ≤ 16 * δ ^ 2 * ∑ u ∈ (box b).filter (fun u => u a = k), potV κ l v Y ω a (phi y u) *
        ‖β (phi y u)‖ ^ 2 + κ ^ 2 / (l : ℝ) ^ 2 * ((C₁ + B) * E) := by
    intro k hk
    have hk' : |k| ≤ b := abs_le.2 (Finset.mem_Icc.1 hk)
    have e : ∀ f : Z3 → ℝ, ∑ u ∈ (box b).filter (fun u => u a = k), potV κ l v Y ω a (phi y u) * f u =
        V k * ∑ u ∈ (box b).filter (fun u => u a = k), f u := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      rw [hVu u h1, h2]
    rw [e fun u => ‖M (phi y u) - β (phi y u)‖ ^ 2, e fun u => ‖β (phi y u)‖ ^ 2]
    have h1 : ∑ u ∈ (box b).filter (fun u => u a = k), ‖M (phi y u) - β (phi y u)‖ ^ 2 ≤
        ∑ u ∈ box b, ‖M (phi y u) - β (phi y u)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => sq_nonneg _
    have h2 := hlay (fun u => β (phi y u)) hβ0 a k hk'
    have h3 : δ ^ 2 / b * ∑ u ∈ box b, ‖β (phi y u)‖ ^ 2 ≤
        16 * δ ^ 2 * ∑ u ∈ (box b).filter (fun u => u a = k), ‖β (phi y u)‖ ^ 2 + C₁ * E := by
      have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbox hC₁.le)))
        (by positivity : 0 ≤ δ ^ 2 / b)
      have h5 : δ ^ 2 / b ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact (pow_le_one₀ hδ.le hδ1).trans hb0
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ C₁ * E)
      rw [one_mul] at h6
      refine h4.trans (le_trans (le_of_eq ?_) (add_le_add le_rfl h6))
      field_simp
    have h7 : ∑ u ∈ (box b).filter (fun u => u a = k), ‖M (phi y u) - β (phi y u)‖ ^ 2 ≤
        16 * δ ^ 2 * ∑ u ∈ (box b).filter (fun u => u a = k), ‖β (phi y u)‖ ^ 2 + (C₁ + B) * E := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (hV0 k)
    have h9 := mul_le_mul_of_nonneg_right (hV1 k) (by positivity : 0 ≤ (C₁ + B) * E)
    linarith
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_const, Int.card_Icc, nsmul_eq_mul] at hsum
  have hc : (((b : ℤ) + 1 - -(b : ℤ)).toNat : ℝ) = 2 * b + 1 := by
    have : ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [hc] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have h1 : C₁ + B ≤ (C₁ + 1) * (1 + B) := by nlinarith [mul_nonneg hC₁.le hB]
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 * (b : ℝ) + 1) * (κ ^ 2 / (l : ℝ) ^ 2) * E)
  calc (2 * (b : ℝ) + 1) * (κ ^ 2 / (l : ℝ) ^ 2 * ((C₁ + B) * E)) =
        (C₁ + B) * ((2 * (b : ℝ) + 1) * (κ ^ 2 / (l : ℝ) ^ 2) * E) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

end WeakExchange.Flex
