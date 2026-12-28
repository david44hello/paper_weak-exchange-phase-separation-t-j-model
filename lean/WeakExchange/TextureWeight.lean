-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TextureLoops
import all WeakExchange.TextureLoops
import all HubbardDoping.Body.Bonds
import all HubbardTexture.Angle.Weight
import Mathlib

/-! # Weight of the labels after spatial multiplication -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

private lemma near_all {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16*l ≤ L)
    (Y : Finset (T3 L)) (h : T3 L → Cfg (T3 L) → ℂ) :
    (∑ x, nearPairs l Y x (h x)) ≤
      3 * (531441 * FixedWeak.wallPairConst) * (l:ℝ)^8 * ∑ c, ∑ z, sqn (hopVec h c z) := by
  let a : Fin 3 := 0
  let p := fun x : T3 L => nearPairs l Y x (h x)
  let s := fun (i : ℕ) (x : T3 L) =>
    if cellIdx l (back L a i) x = cellIdx l (back L a i) (x + ee a) then 0 else p x
  have hl' : (0:ℝ) < l := by positivity
  have hs (i : ℕ) : ∑ x, s i x ≤
      531441 * FixedWeak.wallPairConst * (l:ℝ) *
        (∑ c, ∑ z, sqn (hopVec h c z)) * (l:ℝ)^6 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < (l:ℝ)^6)).mp
      (FixedWeak.wall_nearPairs_le hl hL (back L a i) Y a h)
  calc
    _ ≤ ∑ x, ∑ i ∈ Finset.range (2*l+1), s i x := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨i,hi,hx⟩ := wall_cover (by omega) hL a x
      have hs0 (j : ℕ) (_ : j ∈ Finset.range (2*l+1)) : 0 ≤ s j x := by
        unfold s p
        split_ifs
        · exact le_rfl
        · exact nearPairs_nonneg_aux _ _ _ _
      exact (show p x ≤ s i x by simp [s,hx]).trans (Finset.single_le_sum hs0 hi)
    _ = ∑ i ∈ Finset.range (2*l+1), ∑ x, s i x := Finset.sum_comm
    _ ≤ ∑ _i ∈ Finset.range (2*l+1), 531441 * FixedWeak.wallPairConst * (l:ℝ) *
        (∑ c, ∑ z, sqn (hopVec h c z)) * (l:ℝ)^6 :=
      Finset.sum_le_sum fun i _ => hs i
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have ht : ((2*l+1:ℕ):ℝ) ≤ 3*l := by exact_mod_cast (by omega : 2*l+1 ≤ 3*l)
      have hconst := FixedWeak.wallPairConst_pos
      have hk : 0 ≤ ∑ c, ∑ z, sqn (hopVec h c z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
      ring

theorem family_weight_sum : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L)
    (κ : ℝ) (G : Sections L), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    (∀ Y, IsHoleFamily Y (G Y)) →
    (∀ Y, Integrable (fun ω => errWeight κ l v Y (G Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errWeight κ l v Y (G Y) ω ∂allMeasure _ _ ≤
      C * (l : ℝ) ^ 5 * kinetic G := by
  let C := 24 * (531441 * FixedWeak.wallPairConst)
  have hc : 16 ≤ C := by norm_num [C, FixedWeak.wallPairConst]
  refine ⟨C,by linarith,?_⟩
  intro L _ l v κ G hl hL hκ hκ1 hG
  have hl0 : (0 : ℝ) < l := by positivity
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := (mul_le_mul_of_nonneg_right hc hl0.le).trans hL
    exact_mod_cast this
  have h := fun Y => weight_fixed l hl hL16 v κ hκ hκ1 Y (G Y) (hG Y)
  refine ⟨fun Y => (h Y).1, ?_⟩
  unfold kinetic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => (h Y).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (near_all hl hL16 Y (G Y)) (by positivity)).trans_eq ?_
  unfold C
  field_simp
  ring

end WeakExchange.Texture
