-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FlexCells
public import WeakExchange.FixedWeakWalk
import all WeakExchange.FixedWeakWalk
import Mathlib

/-! # Wall separation and path sums on variable intervals -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

variable [Mesh]

open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardDoping.Loops
open HubbardTexture
open scoped BigOperators

open WeakExchange.FixedWeak
/-! ### Wall-coordinate separation and wall-restricted path summation -/

section WallSum

variable {L : ℕ} [NeZero L]

/-- Coordinate predicate characterizing `cellIdx l v x ≠ cellIdx l v (x + ee a)` via `x a`. -/
def isWallCoord (l : ℕ) (v : T3 L) (a : Fin 3) (ξ : ZMod L) : Prop :=
  Flex.cellIdx l v (Function.update (0 : T3 L) a ξ) ≠
    Flex.cellIdx l v (Function.update (0 : T3 L) a ξ + ee a)

omit [NeZero L] in
lemma cellIdx_ne_iff_isWallCoord (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) :
    Flex.cellIdx l v x ≠ Flex.cellIdx l v (x + ee a) ↔ isWallCoord l v a (x a) := by
  unfold isWallCoord
  have hsame : ∀ y : T3 L, ∀ j : Fin 3, j ≠ a →
      Flex.cellIdx l v y j = Flex.cellIdx l v (y + ee a) j := by
    intro y j hja
    simp [Flex.cellIdx, ee, hja]
  have hcoord1 : Flex.cellIdx l v (Function.update (0 : T3 L) a (x a)) a = Flex.cellIdx l v x a := by
    simp [Flex.cellIdx]
  have hcoord2 :
      Flex.cellIdx l v (Function.update (0 : T3 L) a (x a) + ee a) a =
        Flex.cellIdx l v (x + ee a) a := by
    simp [Flex.cellIdx]
  constructor
  · intro hne heq
    apply hne
    funext j
    by_cases hja : j = a
    · subst hja
      have ha := congrFun heq j
      simpa only [hcoord1, hcoord2] using ha
    · exact hsame x j hja
  · intro hne heq
    apply hne
    funext j
    by_cases hja : j = a
    · subst hja
      have ha := congrFun heq j
      simpa only [hcoord1, hcoord2] using ha
    · exact hsame (Function.update (0 : T3 L) a (x a)) j hja

lemma isWallCoord_separated {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v : T3 L) (a : Fin 3) (ξ : ZMod L) {k : ℕ} (hk : k < l)
    (h1 : isWallCoord l v a ξ) (h2 : isWallCoord l v a (ξ + (k : ZMod L))) :
    k = 0 := by
  let x : T3 L := Function.update (0 : T3 L) a ξ
  have hx1 : Flex.cellIdx l v x ≠ Flex.cellIdx l v (x + Pi.single a 1) := h1
  have hshift :
      x + (k : ZMod L) • (Pi.single a 1 : T3 L) = Function.update (0 : T3 L) a (ξ + (k : ZMod L)) := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [x]
    · simp [x, hja]
  have hx2 : Flex.cellIdx l v (x + (k : ZMod L) • Pi.single a 1) ≠
      Flex.cellIdx l v (x + (k : ZMod L) • Pi.single a 1 + Pi.single a 1) := by
    rw [hshift]
    exact h2
  have hzero := wall_separated l hl hL v x a k hk hx1 hx2
  have ha := congrFun hzero a
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at ha
  have hlt : k < L := by omega
  have hval := congrArg ZMod.val ha
  rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval

open Classical in
lemma bondSq_intStep_wall_sum (l : ℕ) (v : T3 L) (a : Fin 3)
    (h : T3 L → Cfg (T3 L) → ℂ) {p q : Fin 3 → ℤ} (hst : IntStep p q) :
    (∑ x : T3 L,
      if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
      else bondSq h (x + toTorus p) (x + toTorus q)) ≤
    ∑ z : T3 L,
      ((if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) +
        (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0)) *
        (∑ c : Fin 3, sqn (hopVec h c z)) := by
  obtain ⟨c, hq | hp⟩ := hst
  · subst hq
    have hstep : ∀ x : T3 L,
        x + toTorus (p + Pi.single c 1) = (x + toTorus p) + ee c := by
      intro x
      rw [toTorus_add_single, add_assoc]
    have hsum :
        (∑ x : T3 L,
          if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
          else bondSq h (x + toTorus p) (x + toTorus (p + Pi.single c 1))) =
        ∑ z : T3 L,
          (if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) *
            sqn (hopVec h c z) := by
      rw [← Equiv.sum_comp (Equiv.subRight (toTorus p : T3 L))]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if Flex.cellIdx l v (z - toTorus p) = Flex.cellIdx l v (z - toTorus p + ee a) then 0
        else bondSq h (z - toTorus p + toTorus p) (z - toTorus p + toTorus (p + Pi.single c 1))) = _
      rw [sub_add_cancel]
      have hiff :
          Flex.cellIdx l v (z - toTorus p) ≠
            Flex.cellIdx l v (z - toTorus p + ee a) ↔
          isWallCoord l v a (z a - (p a : ZMod L)) := by
        exact cellIdx_ne_iff_isWallCoord l v a (z - toTorus p)
      have heq :
          bondSq h z (z - toTorus p + toTorus (p + Pi.single c 1)) =
            sqn (hopVec h c z) := by
        rw [hstep (z - toTorus p), sub_add_cancel, bondSq_add_ee]
      by_cases hw : isWallCoord l v a (z a - (p a : ZMod L))
      · have hne :
            Flex.cellIdx l v (z - toTorus p) ≠
              Flex.cellIdx l v (z - toTorus p + ee a) := hiff.mpr hw
        rw [ite_eq_right hne, ite_eq_left hw, one_mul, heq]
      · have hne :
            Flex.cellIdx l v (z - toTorus p) =
              Flex.cellIdx l v (z - toTorus p + ee a) :=
          by_contra fun h' => hw (hiff.mp h')
        rw [ite_eq_left hne, ite_eq_right hw, zero_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hle1 : sqn (hopVec h c z) ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.single_le_sum (f := fun c' => sqn (hopVec h c' z))
        (fun c' _ => sqn_nonneg_local (hopVec h c' z)) (Finset.mem_univ c)
    have hnn1 : (0 : ℝ) ≤ if isWallCoord l v a (z a - (p a : ZMod L)) then 1 else 0 := by
      split_ifs <;> positivity
    have hnn2 : (0 : ℝ) ≤ if isWallCoord l v a (z a - ((p + Pi.single c 1 : Fin 3 → ℤ) a : ZMod L))
        then 1 else 0 := by
      split_ifs <;> positivity
    have hnnS : 0 ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.sum_nonneg fun c' _ => sqn_nonneg_local (hopVec h c' z)
    calc
      (if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) * sqn (hopVec h c z)
        ≤ (if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) *
            (∑ c' : Fin 3, sqn (hopVec h c' z)) :=
          mul_le_mul_of_nonneg_left hle1 hnn1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn2) hnnS
  · subst hp
    have hstep : ∀ x : T3 L,
        x + toTorus (q + Pi.single c 1) = (x + toTorus q) + ee c := by
      intro x
      rw [toTorus_add_single, add_assoc]
    have hsum :
        (∑ x : T3 L,
          if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
          else bondSq h (x + toTorus (q + Pi.single c 1)) (x + toTorus q)) =
        ∑ z : T3 L,
          (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0) *
            sqn (hopVec h c z) := by
      rw [← Equiv.sum_comp (Equiv.subRight (toTorus q : T3 L))]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if Flex.cellIdx l v (z - toTorus q) = Flex.cellIdx l v (z - toTorus q + ee a) then 0
        else bondSq h (z - toTorus q + toTorus (q + Pi.single c 1)) (z - toTorus q + toTorus q)) = _
      rw [sub_add_cancel]
      have hiff :
          Flex.cellIdx l v (z - toTorus q) ≠
            Flex.cellIdx l v (z - toTorus q + ee a) ↔
          isWallCoord l v a (z a - (q a : ZMod L)) := by
        exact cellIdx_ne_iff_isWallCoord l v a (z - toTorus q)
      have heq :
          bondSq h (z - toTorus q + toTorus (q + Pi.single c 1)) z =
            sqn (hopVec h c z) := by
        rw [hstep (z - toTorus q), sub_add_cancel, bondSq_sub_ee]
      by_cases hw : isWallCoord l v a (z a - (q a : ZMod L))
      · have hne :
            Flex.cellIdx l v (z - toTorus q) ≠
              Flex.cellIdx l v (z - toTorus q + ee a) := hiff.mpr hw
        rw [ite_eq_right hne, ite_eq_left hw, one_mul, heq]
      · have hne :
            Flex.cellIdx l v (z - toTorus q) =
              Flex.cellIdx l v (z - toTorus q + ee a) :=
          by_contra fun h' => hw (hiff.mp h')
        rw [ite_eq_left hne, ite_eq_right hw, zero_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hle1 : sqn (hopVec h c z) ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.single_le_sum (f := fun c' => sqn (hopVec h c' z))
        (fun c' _ => sqn_nonneg_local (hopVec h c' z)) (Finset.mem_univ c)
    have hnn1 : (0 : ℝ) ≤ if isWallCoord l v a (z a - ((q + Pi.single c 1 : Fin 3 → ℤ) a : ZMod L))
        then 1 else 0 := by
      split_ifs <;> positivity
    have hnn2 : (0 : ℝ) ≤ if isWallCoord l v a (z a - (q a : ZMod L)) then 1 else 0 := by
      split_ifs <;> positivity
    have hnnS : 0 ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.sum_nonneg fun c' _ => sqn_nonneg_local (hopVec h c' z)
    calc
      (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0) * sqn (hopVec h c z)
        ≤ (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0) *
            (∑ c' : Fin 3, sqn (hopVec h c' z)) :=
          mul_le_mul_of_nonneg_left hle1 hnn2
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnn1) hnnS

open Classical in
private lemma hPathCost_intWalk_wall_sum_aux (l : ℕ) (v : T3 L) (a : Fin 3)
    (h : T3 L → Cfg (T3 L) → ℂ) :
    ∀ {p₀ : Fin 3 → ℤ} {Γ : List (Fin 3 → ℤ)},
      IsWalk IntStep p₀ Γ →
      (∑ x : T3 L,
        if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
        else hPathCost h (x + toTorus p₀) (Γ.map (fun w => x + toTorus w))) ≤
      ∑ z : T3 L,
        ((if isWallCoord l v a (z a - (p₀ a : ZMod L)) then (1 : ℝ) else 0) +
          2 * ((Γ.countP (fun w => decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ)) *
          (∑ c : Fin 3, sqn (hopVec h c z))
  | p₀, [], _ => by
      simp only [List.map_nil, hPathCost, ite_self, Finset.sum_const_zero]
      refine Finset.sum_nonneg fun z _ => mul_nonneg ?_
        (Finset.sum_nonneg fun c _ => sqn_nonneg_local (hopVec h c z))
      split_ifs <;> positivity
  | p₀, q :: Γ, hw => by
      have hsplit : ∀ x : T3 L,
          (if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then (0 : ℝ)
           else hPathCost h (x + toTorus p₀)
             ((q :: Γ).map (fun w => x + toTorus w))) =
          (if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
           else bondSq h (x + toTorus p₀) (x + toTorus q)) +
          (if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
           else hPathCost h (x + toTorus q) (Γ.map (fun w => x + toTorus w))) := by
        intro x
        simp only [List.map_cons, hPathCost]
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have h1 := bondSq_intStep_wall_sum l v a h hw.1
      have h2 := hPathCost_intWalk_wall_sum_aux l v a h hw.2
      refine (add_le_add h1 h2).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hnnS : 0 ≤ ∑ c : Fin 3, sqn (hopVec h c z) :=
        Finset.sum_nonneg fun c _ => sqn_nonneg_local (hopVec h c z)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hnnS
      simp only [List.countP_cons]
      by_cases hq : isWallCoord l v a (z a - (q a : ZMod L))
      · simp only [hq, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero]
        linarith

open Classical in
/-- Wall-restricted sum of `hPathCost` along an integer walk, bounded in terms of `countP` of wall
hits among the walk vertices. -/
theorem hPathCost_intWalk_wall_sum (l : ℕ) (v : T3 L) (a : Fin 3)
    (h : T3 L → Cfg (T3 L) → ℂ) {p₀ : Fin 3 → ℤ} {Γ : List (Fin 3 → ℤ)}
    (hw : IsWalk IntStep p₀ Γ) :
    (∑ x : T3 L,
      if Flex.cellIdx l v x = Flex.cellIdx l v (x + ee a) then 0
      else hPathCost h (x + toTorus p₀) (Γ.map (fun w => x + toTorus w))) ≤
    2 * ∑ z : T3 L,
      (((p₀ :: Γ).countP (fun w => decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
        (∑ c : Fin 3, sqn (hopVec h c z)) := by
  refine (hPathCost_intWalk_wall_sum_aux l v a h hw).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hnnS : 0 ≤ ∑ c : Fin 3, sqn (hopVec h c z) :=
    Finset.sum_nonneg fun c _ => sqn_nonneg_local (hopVec h c z)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hnnS
  simp only [List.countP_cons]
  by_cases hp : isWallCoord l v a (z a - (p₀ a : ZMod L))
  · simp only [hp, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    linarith
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero]
    linarith

open Classical in
theorem wall_countP_sum_le {l M_len K_off : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v : T3 L) (a : Fin 3) (ξ : ZMod L) (F : Fin l → List (Fin 3 → ℤ))
    (hlen : ∀ i : Fin l, (F i).length ≤ M_len)
    (hdom : ∀ i : Fin l, ∀ w ∈ F i, -((4 * l : ℕ) : ℤ) ≤ w a ∧ w a < ((6 * l : ℕ) : ℤ))
    (hoff : ∀ (i : Fin l) (η : ℤ),
      η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) → η ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) →
      (F i).countP (fun w => decide (w a = η)) ≤ K_off) :
    (∑ i : Fin l, (F i).countP (fun w => decide (isWallCoord l v a (ξ - (w a : ZMod L))))) ≤
      10 * (2 * M_len + K_off * l) := by
  let P_wall : ℤ → Bool := fun η => decide (isWallCoord l v a (ξ - (η : ZMod L)))
  let Q (m : Fin 10) (η : ℤ) : Prop :=
    ((m.1 : ℤ) - 4) * (l : ℤ) ≤ η ∧ η < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ) ∧
      isWallCoord l v a (ξ - (η : ZMod L))
  have hQ_uniq : ∀ (m : Fin 10) {η₁ η₂ : ℤ}, Q m η₁ → Q m η₂ → η₁ = η₂ := by
    intro m η₁ η₂ h1 h2
    have haux : ∀ {a₁ a₂ : ℤ}, a₁ ≤ a₂ → Q m a₁ → Q m a₂ → a₁ = a₂ := by
      intro a₁ a₂ hle q1 q2
      let k : ℕ := (a₂ - a₁).toNat
      have hk_lt : k < l := by
        dsimp [k]
        have := q1.1
        have := q2.2.1
        omega
      have hk_eq : a₂ = a₁ + (k : ℤ) := by
        dsimp [k]
        omega
      have hcast : (ξ - (a₂ : ZMod L)) + (k : ZMod L) = ξ - (a₁ : ZMod L) := by
        rw [hk_eq]
        push_cast
        ring
      have hk0 := isWallCoord_separated hl hL v a (ξ - (a₂ : ZMod L)) hk_lt q2.2.2
        (by rw [hcast]; exact q1.2.2)
      omega
    rcases le_total η₁ η₂ with hle | hle
    · exact haux hle h1 h2
    · exact (haux hle h2 h1).symm
  have hblock : ∀ m : Fin 10,
      (∑ i : Fin l, (F i).countP (fun w =>
        decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
          w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a))) ≤
      2 * M_len + K_off * l := by
    intro m
    by_cases hex : ∃ η₀ : ℤ, Q m η₀
    · obtain ⟨η₀, hη₀⟩ := hex
      have hpt : ∀ i : Fin l,
          (F i).countP (fun w =>
            decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
              w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) ≤
          (F i).countP (fun w => decide (w a = η₀)) := by
        intro i
        refine List.countP_mono_left ?_
        intro w _ htrue
        dsimp only [P_wall] at htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue ⊢
        exact hQ_uniq m ⟨htrue.1.1, htrue.1.2, htrue.2⟩ hη₀
      refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
      let S₁ : Finset (Fin l) := Finset.univ.filter fun i : Fin l =>
        η₀ = ((4 * l + 2 + i.1 : ℕ) : ℤ)
      let S₂ : Finset (Fin l) := Finset.univ.filter fun i : Fin l =>
        η₀ = ((4 * l + 3 + i.1 : ℕ) : ℤ)
      let S : Finset (Fin l) := S₁ ∪ S₂
      have hS₁ : S₁.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro i₁ hi₁ i₂ hi₂
        have e1 := (Finset.mem_filter.mp hi₁).2
        have e2 := (Finset.mem_filter.mp hi₂).2
        ext
        omega
      have hS₂ : S₂.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro i₁ hi₁ i₂ hi₂
        have e1 := (Finset.mem_filter.mp hi₁).2
        have e2 := (Finset.mem_filter.mp hi₂).2
        ext
        omega
      have hScard : S.card ≤ 2 := (Finset.card_union_le S₁ S₂).trans (by omega)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l)) (· ∈ S)]
      have hfilt_eq : Finset.univ.filter (· ∈ S) = S := by ext i; simp
      rw [hfilt_eq]
      have hpart1 : (∑ i ∈ S, (F i).countP (fun w => decide (w a = η₀))) ≤ 2 * M_len := by
        calc
          (∑ i ∈ S, (F i).countP (fun w => decide (w a = η₀)))
            ≤ ∑ _i ∈ S, M_len :=
              Finset.sum_le_sum fun i _ => (List.countP_le_length).trans (hlen i)
          _ = S.card * M_len := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * M_len := Nat.mul_le_mul_right M_len hScard
      have hpart2 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin l => i ∉ S),
            (F i).countP (fun w => decide (w a = η₀))) ≤ K_off * l := by
        calc
          _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin l => i ∉ S), K_off := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnotS : i ∉ S := (Finset.mem_filter.mp hi).2
              have hne1 : η₀ ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) := fun h =>
                hnotS (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              have hne2 : η₀ ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) := fun h =>
                hnotS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              exact hoff i η₀ hne1 hne2
          _ = (Finset.univ.filter (fun i : Fin l => i ∉ S)).card * K_off := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ l * K_off := by
              have hc : (Finset.univ.filter (fun i : Fin l => i ∉ S)).card ≤ l :=
                (Finset.card_filter_le _ _).trans (by simp)
              exact Nat.mul_le_mul_right K_off hc
          _ = K_off * l := Nat.mul_comm l K_off
      exact Nat.add_le_add hpart1 hpart2
    · push Not at hex
      have hzero : ∀ i : Fin l,
          (F i).countP (fun w =>
            decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
              w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) = 0 := by
        intro i
        rw [List.countP_eq_zero]
        intro w _ htrue
        dsimp only [P_wall] at htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
        exact hex (w a) ⟨htrue.1.1, htrue.1.2, htrue.2⟩
      simp only [hzero, Finset.sum_const_zero]
      exact Nat.zero_le _
  calc
    (∑ i : Fin l, (F i).countP (fun w => P_wall (w a)))
      ≤ ∑ i : Fin l, ∑ m : Fin 10, (F i).countP (fun w =>
          decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
            w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) :=
        Finset.sum_le_sum fun i _ => countP_cover_ten hl P_wall (F i) a (hdom i)
    _ = ∑ m : Fin 10, ∑ i : Fin l, (F i).countP (fun w =>
          decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
            w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) :=
        Finset.sum_comm
    _ ≤ ∑ _m : Fin 10, (2 * M_len + K_off * l) :=
        Finset.sum_le_sum fun m _ => hblock m
    _ = 10 * (2 * M_len + K_off * l) := by simp

end WallSum

end WeakExchange.Flex
