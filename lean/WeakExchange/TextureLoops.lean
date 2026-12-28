-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedWeak
public import HubbardTexture.Angle.Main
public import HubbardSurface.Sec4Boxes
import Mathlib

/-! # Spin exchange in an arbitrary one-hole family -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

/-- The amplitude at the distinguished hole need not have a common
spatial weight with the amplitudes at the other holes. -/
abbrev Sections (L : ℕ) := Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ

variable {L : ℕ} [NeZero L]

def kinetic (G : Sections L) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, sqn (hopVec (G Y) a x)

def mass (G : Sections L) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, sqn (G Y x)

lemma kinetic_nonneg (G : Sections L) : 0 ≤ kinetic G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _

lemma mass_nonneg (G : Sections L) : 0 ≤ mass G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _

private def back (L : ℕ) (a : Fin 3) (i : ℕ) : T3 L := -Pi.single a (i : ZMod L)

omit [NeZero L] in
private lemma cell_back (l : ℕ) (a : Fin 3) (i : ℕ) (x : T3 L) :
    cellIdx l (back L a i) x = cellIdx l 0 (sh a i x) := by
  funext j
  simp [cellIdx, back, sh]

/-- Among these translates at least one puts a given site on a wall.
Otherwise a single cell contains a straight segment longer than its diameter. -/
private lemma wall_cover {l : ℕ} (hl : 1 ≤ l) (hL : 16 * l ≤ L) (a : Fin 3) (x : T3 L) :
    ∃ i ∈ Finset.range (2*l+1), cellIdx l (back L a i) x ≠ cellIdx l (back L a i) (x + ee a) := by
  by_contra! hn
  have aux (i : ℕ) (hi : i ≤ 2*l+1) : cellIdx l 0 x = cellIdx l 0 (sh a i x) := by
    induction i with
    | zero => simp [sh]
    | succ i ih =>
      have h := hn i (Finset.mem_range.mpr (by omega))
      rw [cell_back,cell_back] at h
      have hs : sh a i (x + ee a) = sh a (i+1) x := by
        ext j
        by_cases hj : j = a
        · subst j; simp [sh, add_comm, add_left_comm]
        · simp [sh, hj]
      rw [hs] at h
      exact (ih (by omega)).trans h
  obtain ⟨u,hu,he⟩ := near_of_same_cell l hl (by omega) 0 x _ (aux (2*l+1) le_rfl)
  have ha : (((2*l+1 : ℕ) : ℤ) : ZMod L) = (u a : ZMod L) := by
    simpa [sh] using congrFun he a
  have hd : (L : ℤ) ∣ (((2*l+1 : ℕ) : ℤ) - u a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,ha,sub_self]
  have := abs_le.mp (hu a)
  have hzero := HubbardSurface.Sec4.int_eq_zero_of_dvd_of_abs_lt hd (by omega) (by omega)
  omega

theorem exchange_all :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ) (G : Sections L) (u u' : Fin 3 → ℤ),
      1 ≤ b → C * b ≤ L → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      ∑ Y : Finset (T3 L), ∑ x, pairE (x + tor3 u) (x + tor3 u') (G Y x) ≤
        C * (b : ℝ) ^ 2 * kinetic G := by
  let C := 75 * FixedWeak.wallPairConst
  have hc : 80 ≤ C := by norm_num [C,FixedWeak.wallPairConst]
  refine ⟨C, by linarith, ?_⟩
  intro L _ b G u u' hb hL hu hu' hu0 hu'0 hne
  let l := 5*b
  have hl : 5 ≤ l := by omega
  have hLl : 16*l ≤ L := by
    have h : (80:ℝ) * b ≤ L := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hL
    have : 80*b ≤ L := by exact_mod_cast h
    omega
  let a : Fin 3 := 0
  unfold kinetic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  let p := fun x : T3 L => pairE (x + tor3 u) (x + tor3 u') (G Y x)
  let s := fun (i : ℕ) (x : T3 L) =>
    if cellIdx l (back L a i) x = cellIdx l (back L a i) (x + ee a) then 0 else p x
  have hs (i : ℕ) : ∑ x, s i x ≤
      FixedWeak.wallPairConst * (l:ℝ) * ∑ c, ∑ z, sqn (hopVec (G Y) c z) :=
    FixedWeak.wall_pairE_offsets_le hl hLl (back L a i) a (G Y) (u := u) (u' := u')
      (fun j => (hu j).trans (by omega)) (fun j => (hu' j).trans (by omega)) hu0 hu'0 hne
  calc
    _ ≤ ∑ x, ∑ i ∈ Finset.range (2*l+1), s i x := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨i,hi,hx⟩ := wall_cover (by omega) hLl a x
      have hs0 (j : ℕ) (_ : j ∈ Finset.range (2*l+1)) : 0 ≤ s j x := by
        unfold s p
        split_ifs
        · exact le_rfl
        · exact walk_pairE_nonneg _ _ _
      exact (show p x ≤ s i x by simp [s,hx]).trans (Finset.single_le_sum hs0 hi)
    _ = ∑ i ∈ Finset.range (2*l+1), ∑ x, s i x := Finset.sum_comm
    _ ≤ ∑ _i ∈ Finset.range (2*l+1),
          FixedWeak.wallPairConst * (l:ℝ) * ∑ c, ∑ z, sqn (hopVec (G Y) c z) :=
      Finset.sum_le_sum fun i _ => hs i
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _)
      have ht : ((2*l+1:ℕ):ℝ) ≤ 3*l := by exact_mod_cast (by omega : 2*l+1 ≤ 3*l)
      have hconst := FixedWeak.wallPairConst_pos
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
      unfold C l
      push_cast
      ring

theorem exchange_restricted :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ) (G : Sections L) (u u' : Fin 3 → ℤ),
      1 ≤ b → C * b ≤ L → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      ∑ Y : Finset (T3 L), ∑ x : T3 L, (if x + tor3 u ∉ insert x Y ∧
        x + tor3 u' ∉ insert x Y then
        pairE (x + tor3 u) (x + tor3 u') (G Y x) else 0) ≤
      C * (b : ℝ) ^ 2 * kinetic G := by
  obtain ⟨C,hC,H⟩ := exchange_all
  refine ⟨C,hC,?_⟩
  intro L _ b G u u' hb hL hu hu' hu0 hu'0 hne
  refine le_trans ?_ (H L b G u u' hb hL hu hu' hu0 hu'0 hne)
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact walk_pairE_nonneg _ _ _

end WeakExchange.Texture
