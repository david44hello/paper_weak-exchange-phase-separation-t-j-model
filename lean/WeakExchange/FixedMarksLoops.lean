-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedMarksPointwise
import Mathlib

/-! # Sharp cutoff-weighted singlet loop estimates in strict `ℓ_∞` boxes -/

@[expose] public section
noncomputable section
namespace WeakExchange.FixedMarks

open WeakExchange.Outside WeakExchange.FixedShift WeakExchange.Wall
open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

/-! ### Box-bounded lattice walks to a unit square -/

section BoxLattice

private def InBox {d : ℕ} (B : ℕ) (u : Fin d → ℤ) : Prop :=
  ∀ i, |u i| ≤ (B : ℤ)

private def MovesBox {d : ℕ} (B n : ℕ) (z s t z' s' t' : Fin d → ℤ) : Prop :=
  ∃ l, Plaquette.IsWalk Plaquette.IntStep z l ∧ l.length ≤ n ∧
    Plaquette.walkLast z l = z' ∧
    (Plaquette.walkPerm z l)⁻¹ s = s' ∧
    (Plaquette.walkPerm z l)⁻¹ t = t' ∧
    ∀ q ∈ z :: l, InBox B q

private lemma MovesBox.refl {d : ℕ} (B n : ℕ) (z s t : Fin d → ℤ)
    (hz : InBox B z) : MovesBox B n z s t z s t :=
  ⟨[], trivial, Nat.zero_le _, rfl, by simp [Plaquette.walkPerm], by simp [Plaquette.walkPerm],
    fun q hq => by rcases List.mem_singleton.mp hq with rfl; exact hz⟩

private lemma MovesBox.trans {d B n m k : ℕ} {z s t z₁ s₁ t₁ z₂ s₂ t₂ : Fin d → ℤ}
    (h : MovesBox B n z s t z₁ s₁ t₁) (h' : MovesBox B m z₁ s₁ t₁ z₂ s₂ t₂) (hk : n + m ≤ k) :
    MovesBox B k z s t z₂ s₂ t₂ := by
  obtain ⟨l, w, hl, rfl, rfl, rfl, hb1⟩ := h
  obtain ⟨l', w', hl', rfl, rfl, rfl, hb2⟩ := h'
  refine ⟨l ++ l', Plaquette.isWalk_append.mpr ⟨w, w'⟩, by rw [List.length_append]; omega,
    Plaquette.walkLast_append .., ?_, ?_, ?_⟩
  · rw [Plaquette.walkPerm_append, mul_inv_rev, Equiv.Perm.mul_apply]
  · rw [Plaquette.walkPerm_append, mul_inv_rev, Equiv.Perm.mul_apply]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hb1 q List.mem_cons_self
    · rcases List.mem_append.mp hq' with hql | hql'
      · exact hb1 q (List.mem_cons_of_mem _ hql)
      · exact hb2 q (List.mem_cons_of_mem _ hql')

private lemma MovesBox.step {d B : ℕ} {z y : Fin d → ℤ} (s t : Fin d → ℤ)
    (h : Plaquette.IntStep z y) (hz : InBox B z) (hy : InBox B y) :
    MovesBox B 1 z s t y (Equiv.swap z y s) (Equiv.swap z y t) :=
  ⟨[y], ⟨h, trivial⟩, le_rfl, rfl, by simp [Plaquette.walkPerm], by simp [Plaquette.walkPerm],
    fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hz
      · rcases List.mem_singleton.mp hq' with rfl
        exact hy⟩

private lemma MovesBox.free {d B : ℕ} {z y s t : Fin d → ℤ}
    (h : Plaquette.IntStep z y) (hz : InBox B z) (hy : InBox B y)
    (h1 : s ≠ z) (h2 : s ≠ y) (h3 : t ≠ z) (h4 : t ≠ y) :
    MovesBox B 1 z s t y s t := by
  have hs := MovesBox.step s t h hz hy
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4] at hs

private lemma MovesBox.pushFst {d B : ℕ} {z s t : Fin d → ℤ}
    (h : Plaquette.IntStep z s) (hz : InBox B z) (hs : InBox B s)
    (h3 : t ≠ z) (h4 : t ≠ s) :
    MovesBox B 1 z s t s z t := by
  have hst := MovesBox.step s t h hz hs
  rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4] at hst

private lemma MovesBox.pushSnd {d B : ℕ} {z s t : Fin d → ℤ}
    (h : Plaquette.IntStep z t) (hz : InBox B z) (ht : InBox B t)
    (h1 : s ≠ z) (h2 : s ≠ t) :
    MovesBox B 1 z s t t s z := by
  have hst := MovesBox.step s t h hz ht
  rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2] at hst

private lemma step_toward_box {d b : ℕ} {u v : Fin d → ℤ} {j : Fin d} {a : ℤ}
    (hu : InBox b u) (hv : InBox b v)
    (ha : a = 1 ∧ u j < v j ∨ a = -1 ∧ v j < u j) :
    InBox b (u + Pi.single j a) := by
  intro i
  by_cases hij : i = j
  · subst hij
    have hu0 := abs_le.mp (hu i)
    have hv0 := abs_le.mp (hv i)
    rw [Pi.add_apply, Pi.single_eq_same, abs_le]
    rcases ha with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ <;> constructor <;> omega
  · simpa [Pi.add_apply, Pi.single_eq_of_ne hij] using hu i

private lemma add_single_box {d b : ℕ} {u : Fin d → ℤ} (k : Fin d) {c : ℤ}
    (hu : InBox b u) (hc : c = 1 ∨ c = -1) :
    InBox (b + 1) (u + Pi.single k c) := by
  intro i
  have hu0 := abs_le.mp (hu i)
  rw [Pi.add_apply, abs_le]
  push_cast
  by_cases hik : i = k
  · subst hik
    rw [Pi.single_eq_same]
    rcases hc with rfl | rfl <;> constructor <;> omega
  · rw [Pi.single_eq_of_ne hik]
    constructor <;> omega

private lemma add_two_single_box {d b : ℕ} {u : Fin d → ℤ} {k j : Fin d} {c a : ℤ}
    (hu : InBox b u) (hkj : k ≠ j) (hc : c = 1 ∨ c = -1) (ha : a = 1 ∨ a = -1) :
    InBox (b + 1) (u + Pi.single k c + Pi.single j a) := by
  intro i
  have hu0 := abs_le.mp (hu i)
  rw [Pi.add_apply, Pi.add_apply, abs_le]
  push_cast
  by_cases hik : i = k
  · subst hik
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hkj]
    rcases hc with rfl | rfl <;> constructor <;> omega
  · by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_of_ne (Ne.symm hkj), Pi.single_eq_same]
      rcases ha with rfl | rfl <;> constructor <;> omega
    · rw [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hij]
      constructor <;> omega

private lemma add_single_neg_cancel {d : ℕ} (s : Fin d → ℤ) (j : Fin d) (a : ℤ) :
    s + Pi.single j a + Pi.single j (-a) = s := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma box_mono {d b : ℕ} {u : Fin d → ℤ} (hu : InBox b u) :
    InBox (b + 1) u := by
  intro i
  exact (hu i).trans (by push_cast; omega)

private def ToCornerBox {d : ℕ} (B n : ℕ) (z s t : Fin d → ℤ) : Prop :=
  ∃ (s' : Fin d → ℤ) (j k : Fin d) (a c : ℤ),
    j ≠ k ∧ (a = 1 ∨ a = -1) ∧ (c = 1 ∨ c = -1) ∧
    InBox B s' ∧
    MovesBox B n z s t (s' + Pi.single k c) s' (s' + Pi.single j a)

private lemma ToCornerBox.of_moves {d B n m k : ℕ} {z s t z₁ s₁ t₁ : Fin d → ℤ}
    (h : ToCornerBox B m z₁ s₁ t₁) (h' : MovesBox B n z s t z₁ s₁ t₁) (hk : n + m ≤ k) :
    ToCornerBox B k z s t := by
  obtain ⟨s', j, i, a, c, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s', j, i, a, c, h1, h2, h3, h4, h'.trans h5 hk⟩

private lemma toCornerBox_of_adj {d b : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∀ z s t : Fin d → ℤ,
      InBox b s → InBox b t →
      (∃ (k : Fin d) (c : ℤ), (c = 1 ∨ c = -1) ∧ z = s + Pi.single k c) →
      z ≠ t → Loops.dst t s = m + 1 →
      ToCornerBox (b + 1) (5 * (m + 1)) z s t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rintro z s t hs ht ⟨k, c, hc, rfl⟩ hzt hm
  have hts : t ≠ s := fun h => by rw [h, Loops.dst_self] at hm; omega
  obtain ⟨j, a, ha, hdst⟩ := Loops.exists_dir hts
  have ha' : a = 1 ∨ a = -1 := by omega
  let s_next : Fin d → ℤ := s + Pi.single j a
  change Loops.dst t s_next + 1 = Loops.dst t s at hdst
  have hs_next : InBox b s_next := step_toward_box hs ht ha
  have hsB := box_mono hs
  have hs_nextB := box_mono hs_next
  have caseA : s_next ≠ t →
      ToCornerBox (b + 1) (5 * m + 1) s_next s t := by
    intro hne
    have hm0 : Loops.dst t s_next ≠ 0 := fun h => hne (Loops.eq_of_dst h).symm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : MovesBox (b + 1) 1 s_next s t s s_next t :=
      MovesBox.pushFst (Loops.intStep_symm (Loops.intStep_add s j ha')) hs_nextB hsB hne.symm hts
    have hcancel : s = s_next + Pi.single j (-a) := (add_single_neg_cancel s j a).symm
    have hdst' : Loops.dst t s_next = m' + 1 := by omega
    exact ToCornerBox.of_moves
      (ih m' (by omega) s s_next t hs_next ht ⟨j, -a, by omega, hcancel⟩ hts.symm hdst')
      h1 (by omega)
  have caseB : ∀ (k' : Fin d) (c' : ℤ), (c' = 1 ∨ c' = -1) → k' ≠ j →
      ToCornerBox (b + 1) (5 * m + 3) (s + Pi.single k' c') s t := by
    intro k' c' hc' hkj
    let sk : Fin d → ℤ := s + Pi.single k' c'
    let skj : Fin d → ℤ := sk + Pi.single j a
    have hskB : InBox (b + 1) sk := add_single_box k' hs hc'
    have hskjB : InBox (b + 1) skj := add_two_single_box hs hkj hc' ha'
    have hz : ∀ u : Fin d → ℤ, u = sk → u j = s j := by
      rintro u rfl; simp [sk, hkj.symm]
    have hs1 : s ≠ sk := fun h => by
      have := congrFun h k'
      simp only [sk, Pi.add_apply, Pi.single_eq_same] at this; omega
    have hs2 : s ≠ s_next := fun h => by
      have := congrFun h j
      simp only [s_next, Pi.add_apply, Pi.single_eq_same] at this; omega
    have hs3 : s ≠ skj := fun h => by
      have := congrFun h j
      simp only [skj, sk, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj.symm] at this; omega
    have ht1 : t ≠ sk := fun h => by have := hz t h; omega
    by_cases h0 : t = s_next
    · exact ⟨s, j, k', a, c', hkj.symm, ha', hc', hsB,
        by change MovesBox (b + 1) (5 * m + 3) sk s t sk s s_next; rw [← h0]; exact MovesBox.refl _ _ _ _ _ hskB⟩
    by_cases h1 : t = skj
    · refine ⟨sk, j, k', a, -c', hkj.symm, ha', by omega, hskB, ?_⟩
      have e : sk + Pi.single k' (-c') = s := add_single_neg_cancel s k' c'
      change MovesBox (b + 1) (5 * m + 3) sk s t (sk + Pi.single k' (-c')) sk skj
      rw [e, ← h1]
      exact (MovesBox.refl (b + 1) 0 _ _ _ hskB).trans
        (MovesBox.pushFst (Loops.intStep_symm (Loops.intStep_add s k' hc')) hskB hsB ht1 hts)
        (by omega)
    · have m1 : MovesBox (b + 1) 1 sk s t skj s t :=
        MovesBox.free (Loops.intStep_add sk j ha') hskB hskjB hs1 hs3 ht1 h1
      have m2 : MovesBox (b + 1) 1 skj s t s_next s t := by
        refine MovesBox.free (Loops.intStep_symm ?_) hskjB hs_nextB hs3 hs2 h1 h0
        dsimp only [skj, sk, s_next]
        rw [add_right_comm]
        exact Loops.intStep_add _ k' hc'
      exact ToCornerBox.of_moves (caseA (Ne.symm h0)) (m1.trans m2 le_rfl) (by omega)
  have hskB := add_single_box k hs hc
  by_cases hkj : k = j
  · subst hkj
    by_cases hca : c = a
    · subst hca
      exact ToCornerBox.of_moves (caseA hzt) (MovesBox.refl _ 0 _ _ _ hskB) (by omega)
    · have hca' : c = -a := by omega
      subst hca'
      obtain ⟨i, hik⟩ : ∃ i : Fin d, i ≠ k := by
        have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
        exact exists_ne k
      let sk0 : Fin d → ℤ := s + Pi.single k (-a)
      let si0 : Fin d → ℤ := s + Pi.single i 1
      let ski0 : Fin d → ℤ := sk0 + Pi.single i 1
      have hsiB : InBox (b + 1) si0 := add_single_box i hs (Or.inl rfl)
      have hskiB : InBox (b + 1) ski0 :=
        add_two_single_box hs hik.symm (by omega : (-a = 1 ∨ -a = -1)) (Or.inl rfl)
      have hz1 : ∀ u : Fin d → ℤ, u = ski0 → u k = s k - a := by
        rintro u rfl; simp [ski0, sk0, hik.symm]; ring
      have hz2 : ∀ u : Fin d → ℤ, u = sk0 → u k = s k - a := by
        rintro u rfl; simp [sk0]; ring
      have hz3 : ∀ u : Fin d → ℤ, u = si0 → u k = s k ∧ u i = s i + 1 := by
        rintro u rfl; simp [si0, hik.symm]
      have m1 : MovesBox (b + 1) 1 sk0 s t ski0 s t :=
        MovesBox.free (Loops.intStep_add sk0 i (Or.inl rfl)) hskB hskiB
          (fun h => by have := hz2 _ h; omega)
          (fun h => by have := hz1 _ h; omega) hzt.symm
          (fun h => by have := hz1 _ h; omega)
      have m2 : MovesBox (b + 1) 1 ski0 s t si0 s t := by
        refine MovesBox.free (Loops.intStep_symm ?_) hskiB hsiB
          (fun h => by have := hz1 _ h; omega)
          (fun h => by have := hz3 _ h; omega)
          (fun h => by have := hz1 _ h; omega)
          (fun h => by have := hz3 _ h; omega)
        dsimp only [ski0, sk0, si0]
        rw [add_right_comm]
        exact Loops.intStep_add _ k (by omega)
      exact ToCornerBox.of_moves (caseB i 1 (Or.inl rfl) hik) (m1.trans m2 le_rfl) (by omega)
  · exact ToCornerBox.of_moves (caseB k c hc hkj) (MovesBox.refl _ 0 _ _ _ hskB) (by omega)

private lemma exists_approachBox {d b : ℕ} (M n : ℕ) :
    ∀ z s t : Fin d → ℤ,
      InBox b z → InBox b s → InBox b t →
      z ≠ t → s ≠ t → Loops.dst s z = n + 1 → Loops.dst t s ≤ M → n + 1 ≤ M →
      ∃ z' t', MovesBox (b + 1) n z s t z' s t' ∧
        InBox b t' ∧
        (∃ (k : Fin d) (c : ℤ), (c = 1 ∨ c = -1) ∧ z' = s + Pi.single k c) ∧
        z' ≠ t' ∧ t' ≠ s ∧ Loops.dst t' s ≤ M := by
  induction n with
  | zero =>
    intro z s t hz hs ht hzt hst h1 h2 _
    have hsz : s ≠ z := fun h => by rw [h, Loops.dst_self] at h1; omega
    obtain ⟨j, a, ha, hdst⟩ := Loops.exists_dir hsz
    have e := Loops.eq_of_dst (p := s) (q := z + Pi.single j a) (by omega)
    refine ⟨z, t, MovesBox.refl _ _ _ _ _ (box_mono hz), ht, ⟨j, -a, by omega, ?_⟩,
      hzt, hst.symm, h2⟩
    rw [e]
    exact (add_single_neg_cancel z j a).symm
  | succ n ih =>
    intro z s t hz hs ht hzt hst h1 h2 h3
    have hsz : s ≠ z := fun h => by rw [h, Loops.dst_self] at h1; omega
    obtain ⟨j, a, ha, hdst⟩ := Loops.exists_dir hsz
    have hy_box : InBox b (z + Pi.single j a) := step_toward_box hz hs ha
    have hstep := Loops.intStep_add z j (a := a) (by omega)
    have hsy : s ≠ z + Pi.single j a := fun h => by rw [← h, Loops.dst_self] at hdst; omega
    by_cases hy : z + Pi.single j a = t
    · rw [hy] at hstep hdst hsy
      obtain ⟨z', t', g1, g2⟩ :=
        ih t s z ht hs hz hzt.symm hsz (by omega) (by rw [Loops.dst_comm]; omega) (by omega)
      exact ⟨z', t',
        (MovesBox.pushSnd hstep (box_mono hz) (box_mono ht) hsz hst).trans g1 (by omega), g2⟩
    · obtain ⟨z', t', g1, g2⟩ :=
        ih (z + Pi.single j a) s t hy_box hs ht hy hst (by omega) h2 (by omega)
      exact ⟨z', t',
        (MovesBox.free hstep (box_mono hz) (box_mono hy_box) hsz hsy hzt.symm (Ne.symm hy)).trans
          g1 (by omega), g2⟩

private lemma exists_toCornerBox {d b : ℕ} (hd : 2 ≤ d) {s t : Fin d → ℤ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    (hsb : InBox b s) (htb : InBox b t) :
    ToCornerBox (b + 1) (12 * (d * b)) 0 s t := by
  have h1 : Loops.dst s 0 ≤ d * b := Loops.dst_le fun j => by simpa using hsb j
  have h2 : Loops.dst t s ≤ d * (2 * b) := Loops.dst_le fun j => by
    have h3 := abs_le.mp (hsb j)
    have h4 := abs_le.mp (htb j)
    rw [abs_le]; push_cast; omega
  have h2' : Loops.dst t s ≤ 2 * (d * b) := by rw [Nat.mul_left_comm] at h2; exact h2
  have h0 : Loops.dst s 0 ≠ 0 := fun h => hs (Loops.eq_of_dst h)
  obtain ⟨n, hn⟩ : ∃ n, Loops.dst s 0 = n + 1 := ⟨Loops.dst s 0 - 1, by omega⟩
  have hz0 : InBox b (0 : Fin d → ℤ) := fun _ => by simp
  obtain ⟨z', t', g1, ht', g2, g3, g4, g5⟩ :=
    exists_approachBox (2 * (d * b)) n 0 s t hz0 hsb htb ht.symm hst hn h2' (by omega)
  have h5 : Loops.dst t' s ≠ 0 := fun h => g4 (Loops.eq_of_dst h)
  obtain ⟨m, hm⟩ : ∃ m, Loops.dst t' s = m + 1 := ⟨Loops.dst t' s - 1, by omega⟩
  exact (toCornerBox_of_adj hd m z' s t' hsb ht' g2 g3 hm).of_moves g1 (by omega)

end BoxLattice

/-! ### Sharp Case 1 / Case 2 cutoff-weighted singlet loop bounds -/

section WeightedLoopBounds

lemma singletIn_le_siteOccupation {L : ℕ} [NeZero L]
    (i j x : Sites .d3 L) (g : TJConf (Sites .d3 L) → ℂ) :
    singletIn i j (fun η => η x = none) g ≤ siteOccupation x g := by
  by_cases hix : i = x
  · subst hix
    have h0 : singletIn i j (fun η => η i = none) g = 0 := by
      unfold singletIn
      exact Finset.sum_eq_zero fun η _ => ite_eq_right (fun h => h.2.1 h.1)
    rw [h0]
    exact siteOccupation_nonneg i g
  by_cases hjx : j = x
  · subst hjx
    have h0 : singletIn i j (fun η => η j = none) g = 0 := by
      unfold singletIn
      exact Finset.sum_eq_zero fun η _ => ite_eq_right (fun h => h.2.2 h.1)
    rw [h0]
    exact siteOccupation_nonneg j g
  have hpt : ∀ η : TJConf (Sites .d3 L),
      (if η x = none ∧ η i ≠ none ∧ η j ≠ none then ‖g (swapAt i j η) - g η‖ ^ 2 / 4 else 0) ≤
        (1 / 2) * (if (swapAt i j η) x = none then ‖g (swapAt i j η)‖ ^ 2 else 0) +
        (1 / 2) * (if η x = none then ‖g η‖ ^ 2 else 0) := by
    intro η
    by_cases h : η x = none ∧ η i ≠ none ∧ η j ≠ none
    · have hswx : (swapAt i j η) x = none := by
        simp [swapAt, Equiv.swap_apply_of_ne_of_ne (Ne.symm hix) (Ne.symm hjx), h.1]
      rw [ite_eq_left h, ite_eq_left hswx, ite_eq_left h.1]
      have h1 : ‖g (swapAt i j η) - g η‖ ≤ ‖g (swapAt i j η)‖ + ‖g η‖ := norm_sub_le _ _
      have h2 : ‖g (swapAt i j η) - g η‖ ^ 2 ≤ (‖g (swapAt i j η)‖ + ‖g η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖g (swapAt i j η)‖ - ‖g η‖)]
    · rw [ite_eq_right h]
      split_ifs <;> positivity
  unfold singletIn
  refine (Finset.sum_le_sum fun η _ => hpt η).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Plaquette.sum_swapAt i j (fun η => if η x = none then ‖g η‖ ^ 2 else 0)]
  unfold siteOccupation
  ring

lemma phi_sq_ordCost_le_of_adj {L : ℕ} [NeZero L]
    (ϕ : Sites .d3 L → ℝ) {lip : ℝ}
    {p q : Sites .d3 L} (hqp : |ϕ q - ϕ p| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    ϕ p ^ 2 * ordCost (stdSign _) p q g ≤
      2 * weightedOrdCost (stdSign _) ϕ p q g + lip ^ 2 * siteOccupation q g := by
  have hdiff_sq : (ϕ p - ϕ q) ^ 2 ≤ lip ^ 2 := by
    have hpq : |ϕ p - ϕ q| ≤ lip := by rwa [abs_sub_comm]
    calc
      (ϕ p - ϕ q) ^ 2 = |ϕ p - ϕ q| ^ 2 := (sq_abs _).symm
      _ ≤ lip ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpq 2
  have hpt : ∀ η : TJConf (Sites .d3 L),
      ϕ p ^ 2 * Plaquette.stepCost (stdSign _) p q g η ≤
        2 * (if η p = none then
              (if η q = none then ϕ p ^ 2 * ‖g η‖ ^ 2
               else (1 / 2) * ‖ϕ q • g (swapAt p q η) -
                 (ϕ p * holeSign (stdSign _) p q η) • g η‖ ^ 2)
            else 0) +
        lip ^ 2 * (if η p = none ∧ η q ≠ none then ‖g (swapAt p q η)‖ ^ 2 else 0) := by
    intro η
    unfold Plaquette.stepCost
    by_cases hp : η p = none
    · by_cases hq : η q = none
      · simp only [hp, hq, ↓reduceIte, ne_eq, not_true_eq_false, and_false, mul_zero, add_zero]
        nlinarith [mul_nonneg (sq_nonneg (ϕ p)) (sq_nonneg ‖g η‖)]
      · simp only [hp, hq, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        let u : ℂ := g (swapAt p q η)
        let w : ℂ := holeSign (stdSign _) p q η • g η
        let A : ℂ := ϕ q • u - ϕ p • w
        let B : ℂ := (ϕ p - ϕ q) • u
        have hid : (ϕ p : ℝ) • (u - w) = A + B := by
          simp only [A, B, u, w, Complex.real_smul]
          push_cast; ring
        have hAB : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
          nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
        have hLHS : ϕ p ^ 2 * ((1 / 2) * ‖u - w‖ ^ 2) = (1 / 2) * ‖(ϕ p : ℝ) • (u - w)‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        have hB : ‖B‖ ^ 2 ≤ lip ^ 2 * ‖u‖ ^ 2 := by
          dsimp only [B]
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
        have hA_eq : A = ϕ q • g (swapAt p q η) - (ϕ p * holeSign (stdSign _) p q η) • g η := by
          dsimp only [A, u, w]
          simp only [Complex.real_smul]
          push_cast; ring
        rw [← hA_eq]
        change ϕ p ^ 2 * ((1 / 2) * ‖u - w‖ ^ 2) ≤
          2 * ((1 / 2) * ‖A‖ ^ 2) + lip ^ 2 * ‖u‖ ^ 2
        rw [hLHS, hid]
        linarith
    · simp [hp]
  have hswap_occ :
      (∑ η : TJConf (Sites .d3 L), if η p = none ∧ η q ≠ none then ‖g (swapAt p q η)‖ ^ 2 else 0) ≤
        siteOccupation q g := by
    calc
      _ = ∑ ζ : TJConf (Sites .d3 L),
            if (swapAt p q ζ) p = none ∧ (swapAt p q ζ) q ≠ none then
              ‖g (swapAt p q (swapAt p q ζ))‖ ^ 2 else 0 :=
          (Plaquette.sum_swapAt p q
            (fun η => if η p = none ∧ η q ≠ none then ‖g (swapAt p q η)‖ ^ 2 else 0)).symm
      _ = ∑ ζ : TJConf (Sites .d3 L), if ζ q = none ∧ ζ p ≠ none then ‖g ζ‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun ζ _ => ?_
          rw [Plaquette.swapAt_swapAt, Plaquette.swapAt_right]
          have hleft : (swapAt p q ζ) p = ζ q := by simp [swapAt]
          rw [hleft]
      _ ≤ siteOccupation q g := by
          unfold siteOccupation
          refine Finset.sum_le_sum fun ζ _ => ?_
          by_cases hq : ζ q = none <;> by_cases hp : ζ p = none <;> simp [hq, hp]
  rw [Plaquette.ordCost_eq, Finset.mul_sum]
  refine (Finset.sum_le_sum fun η _ => hpt η).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hswap_occ (sq_nonneg lip))

lemma lip_along_isWalk {L : ℕ} [NeZero L]
    (ϕ : Sites .d3 L → ℝ) {lip : ℝ} (hlip0 : 0 ≤ lip)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip) :
    ∀ {z : Sites .d3 L} {w : List (Sites .d3 L)},
      Plaquette.IsWalk (torusGraph Dim.d3.toNat L).Adj z w →
      ∀ q ∈ z :: w, ∀ x : Sites .d3 L, |ϕ (x + q) - ϕ (x + z)| ≤ (w.length : ℝ) * lip
  | _, [], _, q, hq, x => by
      rcases List.mem_singleton.mp hq with rfl
      simp
  | z, y :: w, hw, q, hq, x => by
      simp only [List.length_cons]
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [sub_self, abs_zero]
        positivity
      · have h1 : |ϕ (x + y) - ϕ (x + z)| ≤ lip := hlip (x + z) (x + y) (Plaquette.adj_add_left hw.1)
        have h2 : |ϕ (x + q) - ϕ (x + y)| ≤ (w.length : ℝ) * lip :=
          lip_along_isWalk ϕ hlip0 hlip hw.2 q hq' x
        calc
          |ϕ (x + q) - ϕ (x + z)| = |(ϕ (x + q) - ϕ (x + y)) + (ϕ (x + y) - ϕ (x + z))| := by ring_nf
          _ ≤ |ϕ (x + q) - ϕ (x + y)| + |ϕ (x + y) - ϕ (x + z)| := abs_add_le _ _
          _ ≤ (w.length : ℝ) * lip + lip := add_le_add h2 h1
          _ = ((w.length + 1 : ℕ) : ℝ) * lip := by push_cast; ring

private lemma sum_high_pathCost_le {L : ℕ} [NeZero L]
    (A : Region .d3 L) {r R lip : ℝ} (hR : 0 < R)
    (ϕ : Sites .d3 L → ℝ)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (P : Sites .d3 L → Prop) [DecidablePred P] (hPA : ∀ x, P x → x ∈ A)
    (g : TJConf (Sites .d3 L) → ℂ) :
    ∀ {z : Sites .d3 L} {w : List (Sites .d3 L)},
      Plaquette.IsWalk (torusGraph Dim.d3.toNat L).Adj z w →
      (∀ q ∈ z :: w, (torusMaxDist q 0 : ℝ) ≤ r) →
      (∀ q ∈ z :: w, ∀ x, P x → ϕ x ^ 2 ≤ 4 * ϕ (x + q) ^ 2) →
      (∑ x : Sites .d3 L,
        if P x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + z) (w.map (x + ·)) else 0) ≤
      (w.length : ℝ) * ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
        4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g)
  | _, [], _, _, _ => by simp [Plaquette.pathCost]
  | z, y :: w, hw, hdist, hpos => by
      simp only [List.map_cons, Plaquette.pathCost, List.length_cons]
      have hsplit : ∀ x : Sites .d3 L,
          (if P x then
            ϕ x ^ 2 * (ordCost (stdSign _) (x + z) (x + y) g +
              Plaquette.pathCost (stdSign _) g (x + y) (w.map (x + ·)))
           else 0) =
          (if P x then ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) g else 0) +
          (if P x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + y) (w.map (x + ·)) else 0) := by
        intro x; by_cases hx : P x <;> simp [hx, mul_add]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have hih := sum_high_pathCost_le A hR ϕ hlip P hPA g hw.2
        (fun q hq => hdist q (List.mem_cons_of_mem z hq))
        (fun q hq => hpos q (List.mem_cons_of_mem z hq))
      have hstep_pt : ∀ x : Sites .d3 L,
          (if P x then ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) g else 0) ≤
            8 * weightedOrdCost (stdSign _) ϕ (x + z) (x + y) g +
            4 * lip ^ 2 * (if x ∈ A then siteOccupation (x + y) g else 0) := by
        intro x
        by_cases hx : P x
        · rw [ite_eq_left hx, ite_eq_left (hPA x hx)]
          have h1 : ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) g ≤
              4 * (ϕ (x + z) ^ 2 * ordCost (stdSign _) (x + z) (x + y) g) := by
            have := mul_le_mul_of_nonneg_right (hpos z List.mem_cons_self x hx)
              (Plaquette.ordCost_nonneg (stdSign _) (x + z) (x + y) g)
            linarith
          have hadj_x : (torusGraph Dim.d3.toNat L).Adj (x + z) (x + y) :=
            Plaquette.adj_add_left hw.1
          have h2 := phi_sq_ordCost_le_of_adj ϕ (hlip (x + z) (x + y) hadj_x) g
          linarith
        · rw [ite_eq_right hx]
          have hw0 := weightedOrdCost_nonneg (stdSign _) ϕ (x + z) (x + y) g
          have ho0 : 0 ≤ (if x ∈ A then siteOccupation (x + y) g else 0) := by
            by_cases hxA : x ∈ A <;> simp [hxA, siteOccupation_nonneg]
          positivity
      have hw_sum :
          (∑ x : Sites .d3 L, weightedOrdCost (stdSign _) ϕ (x + z) (x + y) g) ≤
            (1 / R ^ 2) * weightedKinetic .d3 R ϕ g := by
        let f_edge : Sites .d3 L → Sites .d3 L × Sites .d3 L := fun x => (x + z, x + y)
        have hsub : Finset.univ.image f_edge ⊆ bonds .d3 L Finset.univ := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              Plaquette.adj_add_left hw.1⟩
        have h1 : (∑ x : Sites .d3 L, weightedOrdCost (stdSign _) ϕ (x + z) (x + y) g) ≤
            ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
          rw [← Finset.sum_image (f := fun e : Sites .d3 L × Sites .d3 L =>
            weightedOrdCost (stdSign _) ϕ e.1 e.2 g)
            (fun x₁ _ x₂ _ h => add_right_cancel (Prod.mk.inj h).1)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => weightedOrdCost_nonneg ..
        unfold weightedKinetic
        have heq : (1 / R ^ 2) * (R ^ 2 * ∑ e ∈ bonds .d3 L Finset.univ,
            weightedOrdCost (stdSign _) ϕ e.1 e.2 g) =
            ∑ e ∈ bonds .d3 L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 g := by
          field_simp [hR.ne']
        linarith
      have ho_sum :
          (∑ x : Sites .d3 L, if x ∈ A then siteOccupation (x + y) g else 0) ≤
            occupation .d3 (thicken .d3 r A) g := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← sum_siteOccupation_eq (thicken .d3 r A) g]
        have hinj : Set.InjOn (fun x : Sites .d3 L => x + y) (A : Set (Sites .d3 L)) :=
          fun x₁ _ x₂ _ h => add_right_cancel h
        rw [← Finset.sum_image (f := fun u => siteOccupation u g) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
          (fun _ _ _ => siteOccupation_nonneg _ g)
        rcases Finset.mem_image.mp hu with ⟨x, hxA, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxA, ?_⟩
        have htr : torusMaxDist (x + y) x = torusMaxDist y 0 := by
          simpa [add_comm] using Whitney.torusMaxDist_add_right y 0 x
        rw [htr]
        exact hdist y (List.mem_cons_of_mem z List.mem_cons_self)
      have hstep_sum :
          (∑ x : Sites .d3 L, if P x then ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) g else 0) ≤
            (8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
              4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by
        refine (Finset.sum_le_sum fun x _ => hstep_pt x).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hk8 := mul_le_mul_of_nonneg_left hw_sum (by norm_num : (0 : ℝ) ≤ 8)
        have hk8_eq : 8 * (1 / R ^ 2 * weightedKinetic .d3 R ϕ g) =
            (8 / R ^ 2) * weightedKinetic .d3 R ϕ g := by ring
        have ho4 := mul_le_mul_of_nonneg_left ho_sum (show 0 ≤ 4 * lip ^ 2 by positivity)
        linarith
      push_cast
      linarith

private lemma torusMaxDist_toTorus_le {L K : ℕ} [NeZero L]
    {q : Fin Dim.d3.toNat → ℤ} (hq : ∀ i, |q i| ≤ (K : ℤ)) :
    torusMaxDist (Plaquette.toTorus q : Sites .d3 L) 0 ≤ K := by
  rw [Whitney.torusMaxDist_comm]
  refine (Wall.near_iff_torusMaxDist_le (d := .d3) K 0 (Plaquette.toTorus q)).mp ?_
  exact ⟨q, hq, by funext i; simp [Plaquette.toTorus]⟩

/-- Sharp cutoff-weighted singlet bound for any pair of integer offsets `u, u'` in `[-b, b]³`:
the Lipschitz error scales as `b² lip²` (not `b⁴ lip²`), and the domain thickening radius
required is only `b + 3`. -/
theorem sum_phi_sq_singletIn_offsets_le {L b : ℕ} [NeZero L]
    (hL : 72 * b + 10 ≤ L)
    (A : Region .d3 L) {r R lip : ℝ}
    (hr : ((b + 3 : ℕ) : ℝ) ≤ r) (hR : 0 < R) (hlip0 : 0 ≤ lip)
    (ϕ : Sites .d3 L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (u u' : Fin Dim.d3.toNat → ℤ)
    (hu : ∀ i, |u i| ≤ (b : ℤ)) (hu' : ∀ i, |u' i| ≤ (b : ℤ))
    (g : TJConf (Sites .d3 L) → ℂ) :
    ∑ x : Sites .d3 L,
      ϕ x ^ 2 * singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
        (fun η => η x = none) g ≤
      24 * ((72 * b + 4 : ℕ) : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
  let N : ℕ := 72 * b + 4
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hk_nn := weightedKinetic_nonneg (d := .d3) R ϕ g
  have ho_nn := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
  have hrhs_nn : 0 ≤ 24 * (N : ℝ) ^ 2 *
      ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
        lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by positivity
  let F : (Fin Dim.d3.toNat → ℤ) → Sites .d3 L := Plaquette.toTorus
  have hF0 : F 0 = 0 := by
    funext i; simp [F, Plaquette.toTorus]
  by_cases hdeg : u = 0 ∨ u' = 0 ∨ u = u'
  · have hz : ∀ x : Sites .d3 L,
        singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
          (fun η => η x = none) g = 0 := by
      intro x
      rcases hdeg with rfl | rfl | rfl
      · change singletIn (x + F 0) _ _ g = 0
        rw [hF0, add_zero]
        exact Finset.sum_eq_zero fun η _ => ite_eq_right (fun h => h.2.1 h.1)
      · change singletIn _ (x + F 0) _ g = 0
        rw [hF0, add_zero]
        exact Finset.sum_eq_zero fun η _ => ite_eq_right (fun h => h.2.2 h.1)
      · unfold singletIn
        exact Finset.sum_eq_zero fun η _ => by
          rw [Plaquette.swapAt_self, sub_self, norm_zero]
          split_ifs <;> norm_num
    simp_rw [hz, mul_zero, Finset.sum_const_zero]
    exact hrhs_nn
  have hu0 : u ≠ 0 := fun h => hdeg (Or.inl h)
  have hu'0 : u' ≠ 0 := fun h => hdeg (Or.inr (Or.inl h))
  have hne : u ≠ u' := fun h => hdeg (Or.inr (Or.inr h))
  have hd2 : 2 ≤ Dim.d3.toNat := by decide
  obtain ⟨p, j, k, a, c, hjk, ha, hc, hpB, l_int, hw_int, hlen_int, hlast_int, hp_perm, hq_perm, hbox_int⟩ :=
    exists_toCornerBox hd2 hu0 hu'0 hne hu hu'
  have hlen36 : l_int.length ≤ 36 * b := by
    change l_int.length ≤ 12 * (3 * b) at hlen_int
    omega
  let K : ℕ := b + 3
  let S : Set (Fin Dim.d3.toNat → ℤ) := {q | ∀ i, |q i| ≤ (K : ℤ)}
  have h2KL : 2 * K < L := by dsimp only [K]; omega
  have hinj : Set.InjOn F S := by
    intro q1 h1 q2 h2 h
    funext i
    refine Plaquette.coord_eq_of_toTorus_eq h ?_
    have e1 := abs_le.mp (h1 i)
    have e2 := abs_le.mp (h2 i)
    rw [abs_lt]; omega
  have hwS : ∀ q ∈ (0 : Fin Dim.d3.toNat → ℤ) :: l_int, q ∈ S := fun q hq i =>
    (hbox_int q hq i).trans (by dsimp only [K]; push_cast; omega)
  have hpS : p ∈ S := fun i => (hpB i).trans (by dsimp only [K]; push_cast; omega)
  have hsing : ∀ (i i' : Fin Dim.d3.toNat) (e : ℤ), (e = 1 ∨ e = -1) →
      |(Pi.single i e : Fin Dim.d3.toNat → ℤ) i'| ≤ 1 := by
    intro i i' e he
    by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same]; rcases he with rfl | rfl <;> norm_num
    · rw [Pi.single_eq_of_ne h]; norm_num
  let p_z : Fin Dim.d3.toNat → ℤ := p + Pi.single k c
  let p_q : Fin Dim.d3.toNat → ℤ := p + Pi.single j a
  let p_r : Fin Dim.d3.toNat → ℤ := p_q + Pi.single k c
  have hzS : p_z ∈ S := fun i => by
    have e1 := abs_le.mp (hpB i)
    have e2 := abs_le.mp (hsing k i c hc)
    dsimp only [p_z]; rw [Pi.add_apply, abs_le]; dsimp only [K]; push_cast; constructor <;> omega
  have hqS : p_q ∈ S := fun i => by
    have e1 := abs_le.mp (hpB i)
    have e2 := abs_le.mp (hsing j i a ha)
    dsimp only [p_q]; rw [Pi.add_apply, abs_le]; dsimp only [K]; push_cast; constructor <;> omega
  have hrS : p_r ∈ S := fun i => by
    have e1 := abs_le.mp (hpB i)
    have e2 := abs_le.mp (hsing j i a ha)
    have e3 := abs_le.mp (hsing k i c hc)
    dsimp only [p_r, p_q]; rw [Pi.add_apply, Pi.add_apply, abs_le]; dsimp only [K]; push_cast; constructor <;> omega
  have huS : u ∈ S := fun i => (hu i).trans (by dsimp only [K]; push_cast; omega)
  have hu'S : u' ∈ S := fun i => (hu' i).trans (by dsimp only [K]; push_cast; omega)
  let l_tor : List (Sites .d3 L) := l_int.map F
  let P_c : Sites .d3 L := F p
  let Q_c : Sites .d3 L := F p_q
  let R_c : Sites .d3 L := F p_r
  have hL2 : 2 ≤ L := by omega
  have hw_tor : Plaquette.IsWalk (torusGraph Dim.d3.toNat L).Adj 0 l_tor := by
    rw [← hF0]
    exact Plaquette.isWalk_map F (fun _ _ h => Plaquette.adj_of_intStep hL2 h) hw_int
  have hlast_tor : Plaquette.walkLast 0 l_tor = F p_z := by
    rw [← hF0, Plaquette.walkLast_map, hlast_int]
  have a1 : (torusGraph Dim.d3.toNat L).Adj (Plaquette.walkLast 0 l_tor) P_c := by
    rw [hlast_tor]
    exact Plaquette.adj_of_intStep hL2 (Loops.intStep_symm (Loops.intStep_add p k hc))
  have a2 : (torusGraph Dim.d3.toNat L).Adj P_c Q_c :=
    Plaquette.adj_of_intStep hL2 (Loops.intStep_add p j ha)
  have a3 : (torusGraph Dim.d3.toNat L).Adj Q_c R_c :=
    Plaquette.adj_of_intStep hL2 (Loops.intStep_add p_q k hc)
  have a4 : (torusGraph Dim.d3.toNat L).Adj R_c (Plaquette.walkLast 0 l_tor) := by
    rw [hlast_tor]
    refine Plaquette.adj_of_intStep hL2 (Loops.intStep_symm ?_)
    dsimp only [p_r, p_q, p_z]
    rw [add_right_comm]
    exact Loops.intStep_add _ j ha
  have hneq_q : Plaquette.walkLast 0 l_tor ≠ Q_c := by
    rw [hlast_tor]
    intro h
    have := congrFun (hinj hzS hqS h) j
    simp only [p_z, p_q, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk] at this
    omega
  have hneq_pr : P_c ≠ R_c := by
    intro h
    have := congrFun (hinj hpS hrS h) j
    simp only [p_r, p_q, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk] at this
    omega
  have hv_perm : Plaquette.walkPerm 0 l_tor P_c = F u := by
    have := Loops.walkPerm_inv_map_injOn hinj hwS huS
    rw [hp_perm, hF0] at this
    exact (Equiv.Perm.inv_eq_iff_eq.mp this).symm
  have hw_perm : Plaquette.walkPerm 0 l_tor Q_c = F u' := by
    have := Loops.walkPerm_inv_map_injOn hinj hwS hu'S
    rw [hq_perm, hF0] at this
    exact (Equiv.Perm.inv_eq_iff_eq.mp this).symm
  let L₁ : List (Sites .d3 L) := Plaquette.loop 0 l_tor P_c Q_c R_c
  let L₂ : List (Sites .d3 L) := Plaquette.loop 0 l_tor R_c Q_c P_c
  have hN1 : L₁.length ≤ N := by
    dsimp only [L₁, N, l_tor]
    rw [Plaquette.length_loop, List.length_map]; omega
  have hN2 : L₂.length ≤ N := by
    dsimp only [L₂, N, l_tor]
    rw [Plaquette.length_loop, List.length_map]; omega
  have hN1' : (L₁.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN2' : (L₂.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hsym : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y →
      (torusGraph Dim.d3.toNat L).Adj y x := fun _ _ h => h.symm
  have hWL1 : Plaquette.IsWalk (torusGraph Dim.d3.toNat L).Adj 0 L₁ :=
    Plaquette.isWalk_loop hsym hw_tor a1 a2 a3 a4
  have hWL2 : Plaquette.IsWalk (torusGraph Dim.d3.toNat L).Adj 0 L₂ :=
    Plaquette.isWalk_loop hsym hw_tor a4.symm a3.symm a2.symm a1.symm
  have hmem_S : ∀ z ∈ (0 : Sites .d3 L) :: L₁, ∃ q ∈ S, F q = z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨0, hwS 0 List.mem_cons_self, hF0⟩
    · dsimp only [L₁, Plaquette.loop] at hz'
      rcases List.mem_append.mp hz' with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        exact ⟨q, hwS q (List.mem_cons_of_mem _ hq), rfl⟩
      · rcases List.mem_append.mp h2 with hsq | hback
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsq
          rcases hsq with rfl | rfl | rfl | rfl
          · exact ⟨p, hpS, rfl⟩
          · exact ⟨p_q, hqS, rfl⟩
          · exact ⟨p_r, hrS, rfl⟩
          · rw [hlast_tor]; exact ⟨p_z, hzS, rfl⟩
        · have hm := Plaquette.mem_of_mem_walkBack hback
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨0, hwS 0 List.mem_cons_self, hF0⟩
          · rcases List.mem_map.mp hm' with ⟨q, hq, rfl⟩
            exact ⟨q, hwS q (List.mem_cons_of_mem _ hq), rfl⟩
  have hdist1 : ∀ z ∈ (0 : Sites .d3 L) :: L₁, (torusMaxDist z 0 : ℝ) ≤ r := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hmem_S z hz
    have hdK : (torusMaxDist (F q) 0 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast torusMaxDist_toTorus_le hq
    exact hdK.trans hr
  have hdist2 : ∀ z ∈ (0 : Sites .d3 L) :: L₂, (torusMaxDist z 0 : ℝ) ≤ r := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hdist1 0 List.mem_cons_self
    · exact hdist1 z (List.mem_cons_of_mem _ (Plaquette.mem_loop_symm hz'))
  let Hi : Sites .d3 L → Prop := fun x => 2 * (N : ℝ) * lip < |ϕ x|
  let _ : DecidablePred Hi := Classical.decPred Hi
  have hHiA : ∀ x, Hi x → x ∈ A := fun x hx => by
    apply hsupp
    intro h0
    dsimp only [Hi] at hx
    rw [h0, abs_zero] at hx
    have hnn : 0 ≤ 2 * (N : ℝ) * lip := by positivity
    linarith
  have hpos_of_walk : ∀ {W_l : List (Sites .d3 L)},
      Plaquette.IsWalk (torusGraph Dim.d3.toNat L).Adj 0 W_l → W_l.length ≤ N →
      ∀ q ∈ (0 : Sites .d3 L) :: W_l, ∀ x, Hi x → ϕ x ^ 2 ≤ 4 * ϕ (x + q) ^ 2 := by
    intro W_l hW hWlen q hq x hx
    have hlip_q : |ϕ (x + q) - ϕ (x + 0)| ≤ (W_l.length : ℝ) * lip :=
      lip_along_isWalk ϕ hlip0 hlip hW q hq x
    rw [add_zero] at hlip_q
    have hWlen' : (W_l.length : ℝ) * lip ≤ (N : ℝ) * lip :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hWlen) hlip0
    have habs_diff : |ϕ x| - |ϕ (x + q)| ≤ (N : ℝ) * lip := by
      have h1 : |ϕ x| - |ϕ (x + q)| ≤ |ϕ x - ϕ (x + q)| := abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at h1
      exact h1.trans (hlip_q.trans hWlen')
    have hhalf : (1 / 2) * |ϕ x| < |ϕ (x + q)| := by
      dsimp only [Hi] at hx; linarith
    have hx_le : |ϕ x| ≤ 2 * |ϕ (x + q)| := by linarith
    calc
      ϕ x ^ 2 = |ϕ x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * |ϕ (x + q)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx_le 2
      _ = 4 * |ϕ (x + q)| ^ 2 := by ring
      _ = 4 * ϕ (x + q) ^ 2 := by rw [sq_abs]
  have hroute : ∀ x : Sites .d3 L,
      singletIn (x + F u) (x + F u') (fun η => η x = none) g ≤
        (N : ℝ) * (2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₁.map (x + ·)) +
          Plaquette.pathCost (stdSign _) g (x + 0) (L₂.map (x + ·))) := by
    intro x
    have inj : Function.Injective (x + · : Sites .d3 L → Sites .d3 L) := add_right_injective x
    have e1 := Plaquette.loop_map (x + ·) 0 l_tor P_c Q_c R_c
    have e2 := Plaquette.loop_map (x + ·) 0 l_tor R_c Q_c P_c
    have el : Plaquette.walkLast (x + 0) (l_tor.map (x + ·)) = x + Plaquette.walkLast 0 l_tor :=
      Plaquette.walkLast_map (x + ·) 0 l_tor
    have eg : ∀ z, Plaquette.walkPerm (x + 0) (l_tor.map (x + ·)) (x + z) =
        x + Plaquette.walkPerm 0 l_tor z :=
      fun z => Loops.walkPerm_map_inj inj 0 z l_tor
    have h1 : Plaquette.walkLast (x + 0) (l_tor.map (x + ·)) ≠ x + P_c := by
      rw [el]; exact inj.ne a1.1
    have h2 : Plaquette.walkLast (x + 0) (l_tor.map (x + ·)) ≠ x + Q_c := by
      rw [el]; exact inj.ne hneq_q
    have h3 : Plaquette.walkLast (x + 0) (l_tor.map (x + ·)) ≠ x + R_c := by
      rw [el]; exact inj.ne a4.1.symm
    have c1 := Loops.walkPerm_loop_conj h1 h2 h3 (inj.ne a2.1) (inj.ne hneq_pr) (inj.ne a3.1)
    have c2 := Loops.walkPerm_loop_conj h3 h2 h1 (inj.ne a3.1.symm)
      (inj.ne hneq_pr.symm) (inj.ne a2.1.symm)
    obtain ⟨k0, k1⟩ := Loops.walkPerm_mem_loop (p := x + P_c) (q := x + Q_c) h3
    have ginj := (Plaquette.walkPerm (0 : Sites .d3 L) l_tor).injective
    rw [eg, eg, eg] at c1 c2
    rw [eg] at k0 k1
    rw [← hv_perm, ← hw_perm]
    have main := Plaquette.singletIn_le_of_loops (stdSign _) g (x := x + 0)
      (i := x + Plaquette.walkPerm 0 l_tor P_c)
      (j := x + Plaquette.walkPerm 0 l_tor Q_c)
      (k := x + Plaquette.walkPerm 0 l_tor R_c)
      (l₁ := Plaquette.loop (x + 0) (l_tor.map (x + ·)) (x + P_c) (x + Q_c) (x + R_c))
      (l₂ := Plaquette.loop (x + 0) (l_tor.map (x + ·)) (x + R_c) (x + Q_c) (x + P_c))
      (n := N)
      (by rw [e1, List.length_map]; exact hN1)
      (by rw [e2, List.length_map]; exact hN2)
      (Plaquette.walkLast_loop ..) (Plaquette.walkLast_loop ..) c1 c2
      (inj.ne (ginj.ne a2.1)) (inj.ne (ginj.ne hneq_pr)) (inj.ne (ginj.ne a3.1)) k0 k1
      (fun y hy => Plaquette.mem_loop_symm hy)
    rw [e1, e2] at main
    have hsing_eq :
        singletIn (x + Plaquette.walkPerm 0 l_tor P_c) (x + Plaquette.walkPerm 0 l_tor Q_c)
          (fun η => η x = none) g =
        singletIn (x + Plaquette.walkPerm 0 l_tor P_c) (x + Plaquette.walkPerm 0 l_tor Q_c)
          (fun η => η (x + 0) = none) g := by
      unfold singletIn
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [add_zero]
    rw [hsing_eq]
    exact main
  have hpt : ∀ x : Sites .d3 L,
      ϕ x ^ 2 * singletIn (x + F u) (x + F u') (fun η => η x = none) g ≤
        (if x ∈ A then 4 * (N : ℝ) ^ 2 * lip ^ 2 * siteOccupation x g else 0) +
        (N : ℝ) *
          (2 * (if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₁.map (x + ·)) else 0) +
           (if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₂.map (x + ·)) else 0)) := by
    intro x
    have hlo_nn : 0 ≤ (if x ∈ A then 4 * (N : ℝ) ^ 2 * lip ^ 2 * siteOccupation x g else 0) := by
      split_ifs
      · have := siteOccupation_nonneg x g; positivity
      · exact le_rfl
    have hp1_nn : 0 ≤ Plaquette.pathCost (stdSign _) g (x + 0) (L₁.map (x + ·)) := by
      rw [← Plaquette.sum_walkCost]
      exact Finset.sum_nonneg fun η _ => Plaquette.walkCost_nonneg ..
    have hp2_nn : 0 ≤ Plaquette.pathCost (stdSign _) g (x + 0) (L₂.map (x + ·)) := by
      rw [← Plaquette.sum_walkCost]
      exact Finset.sum_nonneg fun η _ => Plaquette.walkCost_nonneg ..
    have hhi_nn : 0 ≤ (N : ℝ) *
        (2 * (if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₁.map (x + ·)) else 0) +
         (if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₂.map (x + ·)) else 0)) := by
      by_cases hH : Hi x <;> simp only [hH, ↓reduceIte] <;> positivity
    by_cases h0 : ϕ x = 0
    · have h0_lhs : ϕ x ^ 2 * singletIn (x + F u) (x + F u') (fun η => η x = none) g = 0 := by
        rw [h0]; ring
      rw [h0_lhs]
      exact add_nonneg hlo_nn hhi_nn
    · by_cases hH : Hi x
      · simp only [hH, ↓reduceIte]
        have hm := mul_le_mul_of_nonneg_left (hroute x) (sq_nonneg (ϕ x))
        linarith
      · have hxA : x ∈ A := hsupp x h0
        rw [ite_eq_left hxA]
        have hphi_sq : ϕ x ^ 2 ≤ 4 * (N : ℝ) ^ 2 * lip ^ 2 := by
          have hle : |ϕ x| ≤ 2 * (N : ℝ) * lip := le_of_not_gt hH
          calc
            ϕ x ^ 2 = |ϕ x| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * (N : ℝ) * lip) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ = 4 * (N : ℝ) ^ 2 * lip ^ 2 := by ring
        have hsing_occ := singletIn_le_siteOccupation (x + F u) (x + F u') x g
        have h1 : ϕ x ^ 2 * singletIn (x + F u) (x + F u') (fun η => η x = none) g ≤
            (4 * (N : ℝ) ^ 2 * lip ^ 2) * siteOccupation x g :=
          mul_le_mul hphi_sq hsing_occ (Crude.singletIn_nonneg _ _ _ g) (by positivity)
        linarith
  have hsum_lo :
      (∑ x : Sites .d3 L, if x ∈ A then 4 * (N : ℝ) ^ 2 * lip ^ 2 * siteOccupation x g else 0) ≤
        4 * (N : ℝ) ^ 2 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by
    have hA_sub : A ⊆ thicken .d3 r A := Crude.self_subset_thicken hr0 A
    have hocc_A : (∑ x : Sites .d3 L, if x ∈ A then siteOccupation x g else 0) =
        occupation .d3 A g := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        sum_siteOccupation_eq A g]
    have h4 : (∑ x : Sites .d3 L,
        if x ∈ A then 4 * (N : ℝ) ^ 2 * lip ^ 2 * siteOccupation x g else 0) =
        4 * (N : ℝ) ^ 2 * lip ^ 2 *
          ∑ x : Sites .d3 L, if x ∈ A then siteOccupation x g else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [h4, hocc_A]
    exact mul_le_mul_of_nonneg_left (Crude.occupation_mono hA_sub g) (by positivity)
  have E_step : 0 ≤ (8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
      4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by positivity
  have hsum_hi1 :
      (∑ x : Sites .d3 L,
        if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₁.map (x + ·)) else 0) ≤
      (N : ℝ) * ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
        4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g) :=
    (sum_high_pathCost_le A hR ϕ hlip Hi hHiA g hWL1 hdist1 (hpos_of_walk hWL1 hN1)).trans
      (mul_le_mul_of_nonneg_right hN1' E_step)
  have hsum_hi2 :
      (∑ x : Sites .d3 L,
        if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₂.map (x + ·)) else 0) ≤
      (N : ℝ) * ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
        4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g) :=
    (sum_high_pathCost_le A hR ϕ hlip Hi hHiA g hWL2 hdist2 (hpos_of_walk hWL2 hN2)).trans
      (mul_le_mul_of_nonneg_right hN2' E_step)
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hhi_tot :
      (N : ℝ) *
        (2 * (∑ x : Sites .d3 L,
            if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₁.map (x + ·)) else 0) +
         (∑ x : Sites .d3 L,
            if Hi x then ϕ x ^ 2 * Plaquette.pathCost (stdSign _) g (x + 0) (L₂.map (x + ·)) else 0)) ≤
      3 * (N : ℝ) ^ 2 *
        ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
    have hadd := add_le_add (mul_le_mul_of_nonneg_left hsum_hi1 (by norm_num : (0 : ℝ) ≤ 2)) hsum_hi2
    have hmul := mul_le_mul_of_nonneg_left hadd hN_nn
    linarith [show (N : ℝ) *
        (2 * ((N : ℝ) * ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
            4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g)) +
          (N : ℝ) * ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
            4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g)) =
      3 * (N : ℝ) ^ 2 *
        ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g) by ring]
  have htot := add_le_add hsum_lo hhi_tot
  have hfin :
      4 * (N : ℝ) ^ 2 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g +
        3 * (N : ℝ) ^ 2 *
          ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
            4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g) ≤
      24 * (N : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
    have hdiff :
        24 * (N : ℝ) ^ 2 *
          ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
            lip ^ 2 * occupation .d3 (thicken .d3 r A) g) -
        (4 * (N : ℝ) ^ 2 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g +
          3 * (N : ℝ) ^ 2 *
            ((8 / R ^ 2) * weightedKinetic .d3 R ϕ g +
              4 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g)) =
        8 * (N : ℝ) ^ 2 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by ring
    have hrem : 0 ≤ 8 * (N : ℝ) ^ 2 * lip ^ 2 * occupation .d3 (thicken .d3 r A) g := by positivity
    linarith
  exact htot.trans hfin

end WeightedLoopBounds

/-! ### Covering ball singlet sums by integer offset pairs -/

section BallSingletSums

/-- Local singlet sum for pairs in the radius-`b` ball around site `x`. -/
def nearBallSingletsGen {L : ℕ} [NeZero L] (b : ℕ) (x : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) : ℝ :=
  ∑ p ∈ thicken .d3 (b : ℝ) {x}, ∑ q ∈ thicken .d3 (b : ℝ) {x},
    singletIn p q (fun η => η x = none) g

lemma nearBallSinglets_eq_gen {L : ℕ} [NeZero L] (l : ℕ) (x : Sites .d3 L)
    (g : TJConf (Sites .d3 L) → ℂ) :
    nearBallSinglets l x g = nearBallSingletsGen (4 * l) x g := by
  unfold nearBallSinglets nearBallSingletsGen
  have hc : (4 * (l : ℝ)) = ((4 * l : ℕ) : ℝ) := by push_cast; rfl
  rw [hc]

private abbrev boxOffsets (b : ℕ) : Type := Fin Dim.d3.toNat → Fin (2 * b + 1)

private def boxOffsetVec (b : ℕ) (i : boxOffsets b) : Fin Dim.d3.toNat → ℤ :=
  fun j => ((i j).val : ℤ) - (b : ℤ)

private lemma boxOffsetVec_bound (b : ℕ) (i : boxOffsets b) (j : Fin Dim.d3.toNat) :
    |boxOffsetVec b i j| ≤ (b : ℤ) := by
  dsimp only [boxOffsetVec]
  have hi := (i j).isLt
  apply abs_le.mpr
  constructor <;> omega

private lemma boxOffsets_card_le {b : ℕ} (hb : 1 ≤ b) :
    (Fintype.card (boxOffsets b) : ℝ) ≤ 27 * (b : ℝ) ^ 3 := by
  have hc : (Fintype.card (boxOffsets b) : ℝ) = (((2 * b + 1 : ℕ) : ℝ) ^ 3) := by
    change ((Fintype.card (Fin 3 → Fin (2 * b + 1)) : ℕ) : ℝ) = _
    simp
  have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h3 : ((2 * b + 1 : ℕ) : ℝ) ≤ 3 * (b : ℝ) := by push_cast; linarith
  calc
    _ = (((2 * b + 1 : ℕ) : ℝ) ^ 3) := hc
    _ ≤ (3 * (b : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
    _ = 27 * (b : ℝ) ^ 3 := by ring

private lemma sum_thicken_singleton_le_offsets {L : ℕ} [NeZero L]
    (b : ℕ) (x : Sites .d3 L) (F : Sites .d3 L → ℝ) (hF : ∀ q, 0 ≤ F q) :
    ∑ q ∈ thicken .d3 (b : ℝ) {x}, F q ≤
      ∑ i : boxOffsets b, F (x + Plaquette.toTorus (boxOffsetVec b i)) := by
  have hcover : ∀ q ∈ thicken .d3 (b : ℝ) {x},
      ∃ i : boxOffsets b, x + Plaquette.toTorus (boxOffsetVec b i) = q := by
    intro q hq
    have hdist_r : (torusMaxDist q x : ℝ) ≤ (b : ℝ) := by
      rcases (Finset.mem_filter.mp hq).2 with ⟨y, hy, hd⟩
      rcases Finset.mem_singleton.mp hy with rfl
      exact hd
    have hdist : torusMaxDist x q ≤ b := by
      rw [Whitney.torusMaxDist_comm]
      exact_mod_cast hdist_r
    obtain ⟨u, hu, rfl⟩ := (Wall.near_iff_torusMaxDist_le (d := .d3) b x q).mpr hdist
    let i : boxOffsets b := fun j =>
      ⟨(u j + (b : ℤ)).toNat, by have := abs_le.mp (hu j); omega⟩
    refine ⟨i, ?_⟩
    funext j
    have hj : boxOffsetVec b i j = u j := by
      dsimp only [boxOffsetVec, i]
      have := abs_le.mp (hu j)
      omega
    simp [Plaquette.toTorus, hj]
  have hpt : ∀ q ∈ thicken .d3 (b : ℝ) {x},
      F q ≤ ∑ i : boxOffsets b,
        if x + Plaquette.toTorus (boxOffsetVec b i) = q then F q else 0 := by
    intro q hq
    obtain ⟨i, hi⟩ := hcover q hq
    calc
      F q = (if x + Plaquette.toTorus (boxOffsetVec b i) = q then F q else 0) :=
        (ite_eq_left hi).symm
      _ ≤ ∑ i' : boxOffsets b,
            if x + Plaquette.toTorus (boxOffsetVec b i') = q then F q else 0 :=
        Finset.single_le_sum
          (f := fun i' : boxOffsets b =>
            if x + Plaquette.toTorus (boxOffsetVec b i') = q then F q else 0)
          (fun i' _ => by
            by_cases h : x + Plaquette.toTorus (boxOffsetVec b i') = q
            · rw [ite_eq_left h]; exact hF q
            · rw [ite_eq_right h])
          (Finset.mem_univ i)
  calc
    ∑ q ∈ thicken .d3 (b : ℝ) {x}, F q ≤
        ∑ q ∈ thicken .d3 (b : ℝ) {x}, ∑ i : boxOffsets b,
          if x + Plaquette.toTorus (boxOffsetVec b i) = q then F q else 0 :=
      Finset.sum_le_sum hpt
    _ = ∑ i : boxOffsets b, ∑ q ∈ thicken .d3 (b : ℝ) {x},
          if x + Plaquette.toTorus (boxOffsetVec b i) = q then F q else 0 :=
      Finset.sum_comm
    _ ≤ ∑ i : boxOffsets b, F (x + Plaquette.toTorus (boxOffsetVec b i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        (∑ q ∈ thicken .d3 (b : ℝ) {x},
            if x + Plaquette.toTorus (boxOffsetVec b i) = q then F q else 0) ≤
          ∑ q : Sites .d3 L,
            if x + Plaquette.toTorus (boxOffsetVec b i) = q then F q else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun q _ _ => by
              by_cases h : x + Plaquette.toTorus (boxOffsetVec b i) = q
              · rw [ite_eq_left h]; exact hF q
              · rw [ite_eq_right h])
        _ = F (x + Plaquette.toTorus (boxOffsetVec b i)) := by simp

/-- Explicit constant for `sum_phi_sq_nearBallSingletsGen_le`. -/
def nearBallGenConst : ℝ := 27 ^ 2 * (24 * 76 ^ 2)

lemma nearBallGenConst_pos : 0 < nearBallGenConst := by
  unfold nearBallGenConst; norm_num

/-- Sharp global cutoff-weighted bound for `nearBallSingletsGen b`. -/
theorem sum_phi_sq_nearBallSingletsGen_le {L b : ℕ} [NeZero L]
    (hb : 1 ≤ b) (hL : 72 * b + 10 ≤ L)
    (A : Region .d3 L) {r R lip : ℝ}
    (hr : ((b + 3 : ℕ) : ℝ) ≤ r) (hR : 0 < R) (hlip0 : 0 ≤ lip)
    (ϕ : Sites .d3 L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    ∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSingletsGen b x g ≤
      nearBallGenConst * (b : ℝ) ^ 8 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
  let E : ℝ := (1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
    lip ^ 2 * occupation .d3 (thicken .d3 r A) g
  have hE : 0 ≤ E := by
    have := weightedKinetic_nonneg (d := .d3) R ϕ g
    have := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
    positivity
  let K_off : ℝ := 24 * ((72 * b + 4 : ℕ) : ℝ) ^ 2 * E
  have hK_off : 0 ≤ K_off := by positivity
  have hpt : ∀ x : Sites .d3 L,
      nearBallSingletsGen b x g ≤
        ∑ i : boxOffsets b, ∑ i' : boxOffsets b,
          singletIn (x + Plaquette.toTorus (boxOffsetVec b i))
            (x + Plaquette.toTorus (boxOffsetVec b i')) (fun η => η x = none) g := by
    intro x
    unfold nearBallSingletsGen
    refine (sum_thicken_singleton_le_offsets b x
      (fun p => ∑ q ∈ thicken .d3 (b : ℝ) {x}, singletIn p q (fun η => η x = none) g)
      (fun p => Finset.sum_nonneg fun q _ => Crude.singletIn_nonneg p q _ g)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    exact sum_thicken_singleton_le_offsets b x
      (fun q => singletIn (x + Plaquette.toTorus (boxOffsetVec b i)) q (fun η => η x = none) g)
      (fun q => Crude.singletIn_nonneg _ q _ g)
  have h1 : (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSingletsGen b x g) ≤
      ∑ i : boxOffsets b, ∑ i' : boxOffsets b,
        ∑ x : Sites .d3 L,
          ϕ x ^ 2 * singletIn (x + Plaquette.toTorus (boxOffsetVec b i))
            (x + Plaquette.toTorus (boxOffsetVec b i')) (fun η => η x = none) g := by
    refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hpt x) (sq_nonneg (ϕ x))).trans (le_of_eq ?_)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : (∑ i : boxOffsets b, ∑ i' : boxOffsets b,
      ∑ x : Sites .d3 L,
        ϕ x ^ 2 * singletIn (x + Plaquette.toTorus (boxOffsetVec b i))
          (x + Plaquette.toTorus (boxOffsetVec b i')) (fun η => η x = none) g) ≤
      ((Fintype.card (boxOffsets b) : ℝ) * (Fintype.card (boxOffsets b) : ℝ)) * K_off := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
      sum_phi_sq_singletIn_offsets_le hL A hr hR hlip0 ϕ hsupp hlip
        (boxOffsetVec b i) (boxOffsetVec b i')
        (boxOffsetVec_bound b i) (boxOffsetVec_bound b i') g).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hcard := boxOffsets_card_le hb
  have hc_nn : 0 ≤ (Fintype.card (boxOffsets b) : ℝ) := Nat.cast_nonneg _
  have hc2 : (Fintype.card (boxOffsets b) : ℝ) * (Fintype.card (boxOffsets b) : ℝ) ≤
      (27 * (b : ℝ) ^ 3) * (27 * (b : ℝ) ^ 3) :=
    mul_le_mul hcard hcard hc_nn (by positivity)
  have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h76 : ((72 * b + 4 : ℕ) : ℝ) ≤ 76 * (b : ℝ) := by push_cast; linarith
  have hK_le : K_off ≤ (24 * 76 ^ 2 * (b : ℝ) ^ 2) * E := by
    dsimp only [K_off]
    have hsq : ((72 * b + 4 : ℕ) : ℝ) ^ 2 ≤ (76 * (b : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h76 2
    calc
      24 * ((72 * b + 4 : ℕ) : ℝ) ^ 2 * E ≤ 24 * (76 * (b : ℝ)) ^ 2 * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hE
      _ = (24 * 76 ^ 2 * (b : ℝ) ^ 2) * E := by ring
  calc
    ∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSingletsGen b x g ≤
        ((Fintype.card (boxOffsets b) : ℝ) * (Fintype.card (boxOffsets b) : ℝ)) * K_off :=
      h1.trans h2
    _ ≤ ((27 * (b : ℝ) ^ 3) * (27 * (b : ℝ) ^ 3)) * ((24 * 76 ^ 2 * (b : ℝ) ^ 2) * E) :=
      mul_le_mul hc2 hK_le hK_off (by positivity)
    _ = nearBallGenConst * (b : ℝ) ^ 8 * E := by unfold nearBallGenConst; ring

/-- Sharp global cutoff-weighted bound for `(∑ x, ϕ(x)² siteNeighborSinglets + nearBallSinglets)`
normalized by `l³` and `l⁶`. -/
theorem sum_phi_sq_global_singlets_le {L l : ℕ} [NeZero L]
    (hl : 1 ≤ l) (hL : 288 * l + 10 ≤ L)
    (A : Region .d3 L) {r R lip : ℝ}
    (hr : ((4 * l + 3 : ℕ) : ℝ) ≤ r) (hR : 0 < R) (hlip0 : 0 ≤ lip)
    (ϕ : Sites .d3 L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites .d3 L, (torusGraph Dim.d3.toNat L).Adj x y → |ϕ y - ϕ x| ≤ lip)
    (g : TJConf (Sites .d3 L) → ℂ) :
    (∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 +
      (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 ≤
      (4 ^ 8 * nearBallGenConst + 6 * 27 * 4 ^ 5 * (24 * 76 ^ 2)) * (l : ℝ) ^ 2 *
        ((1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
          lip ^ 2 * occupation .d3 (thicken .d3 r A) g) := by
  let b : ℕ := 4 * l
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hLb : 72 * b + 10 ≤ L := by dsimp [b]; omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  let E : ℝ := (1 / R ^ 2) * weightedKinetic .d3 R ϕ g +
    lip ^ 2 * occupation .d3 (thicken .d3 r A) g
  have hE : 0 ≤ E := by
    have := weightedKinetic_nonneg (d := .d3) R ϕ g
    have := Crude.occupation_nonneg .d3 (thicken .d3 r A) g
    positivity
  -- Part 1: `nearBallSinglets`
  have hnear : (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSinglets l x g) / (l : ℝ) ^ 6 ≤
      (4 ^ 8 * nearBallGenConst) * (l : ℝ) ^ 2 * E := by
    simp_rw [nearBallSinglets_eq_gen]
    have h1 := sum_phi_sq_nearBallSingletsGen_le (b := b) hb hLb A hr hR hlip0 ϕ hsupp hlip g
    calc
      (∑ x : Sites .d3 L, ϕ x ^ 2 * nearBallSingletsGen b x g) / (l : ℝ) ^ 6 ≤
          (nearBallGenConst * (b : ℝ) ^ 8 * E) / (l : ℝ) ^ 6 :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ = (4 ^ 8 * nearBallGenConst) * (l : ℝ) ^ 2 * E := by
        dsimp only [b]; push_cast
        field_simp [hl_pos.ne']
  -- Part 2: `siteNeighborSinglets`
  let K_off : ℝ := 24 * ((72 * b + 4 : ℕ) : ℝ) ^ 2 * E
  have hK_off : 0 ≤ K_off := by positivity
  have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h76 : ((72 * b + 4 : ℕ) : ℝ) ≤ 76 * (b : ℝ) := by push_cast; linarith
  have hK_le : K_off ≤ (24 * 76 ^ 2 * (b : ℝ) ^ 2) * E := by
    dsimp only [K_off]
    have hsq : ((72 * b + 4 : ℕ) : ℝ) ^ 2 ≤ (76 * (b : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h76 2
    calc
      24 * ((72 * b + 4 : ℕ) : ℝ) ^ 2 * E ≤ 24 * (76 * (b : ℝ)) ^ 2 * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hE
      _ = (24 * 76 ^ 2 * (b : ℝ) ^ 2) * E := by ring
  have hunit_bound : ∀ (a : Fin Dim.d3.toNat) (s : ℤ), (s = 1 ∨ s = -1) →
      ∀ j, |(Pi.single a s : Fin Dim.d3.toNat → ℤ) j| ≤ (b : ℤ) := by
    intro a s hs j
    by_cases hj : j = a
    · subst hj; rw [Pi.single_eq_same]
      rcases hs with rfl | rfl <;> simp <;> omega
    · rw [Pi.single_eq_of_ne hj]; simp
  have hplus_tor (a : Fin Dim.d3.toNat) :
      (Plaquette.toTorus (Pi.single a (1 : ℤ)) : Sites .d3 L) = Pi.single a 1 := by
    funext j
    by_cases hj : j = a
    · subst hj; simp [Plaquette.toTorus]
    · simp [Plaquette.toTorus, Pi.single_eq_of_ne hj]
  have hminus_tor (a : Fin Dim.d3.toNat) :
      (Plaquette.toTorus (Pi.single a (-1 : ℤ)) : Sites .d3 L) = -Pi.single a 1 := by
    funext j
    by_cases hj : j = a
    · subst hj; simp [Plaquette.toTorus]
    · simp [Plaquette.toTorus, Pi.single_eq_of_ne hj]
  have hsite_pt : ∀ x : Sites .d3 L,
      siteNeighborSinglets l x g ≤
        ∑ a : Fin Dim.d3.toNat, ∑ i : boxOffsets b,
          (singletIn (x + Plaquette.toTorus (Pi.single a (1 : ℤ)))
              (x + Plaquette.toTorus (boxOffsetVec b i)) (fun η => η x = none) g +
           singletIn (x + Plaquette.toTorus (Pi.single a (-1 : ℤ)))
              (x + Plaquette.toTorus (boxOffsetVec b i)) (fun η => η x = none) g) := by
    intro x
    unfold siteNeighborSinglets
    have hc : (4 * (l : ℝ)) = (b : ℝ) := by dsimp [b]; push_cast; rfl
    rw [hc]
    refine Finset.sum_le_sum fun a _ => ?_
    have hrew : ∀ q : Sites .d3 L,
        singletIn (x + (Pi.single a 1 : Sites .d3 L)) q (fun η => η x = none) g +
          singletIn (x - (Pi.single a 1 : Sites .d3 L)) q (fun η => η x = none) g =
        singletIn (x + Plaquette.toTorus (Pi.single a (1 : ℤ))) q (fun η => η x = none) g +
          singletIn (x + Plaquette.toTorus (Pi.single a (-1 : ℤ))) q (fun η => η x = none) g := by
      intro q
      rw [hplus_tor, hminus_tor, sub_eq_add_neg]
    simp_rw [hrew]
    exact sum_thicken_singleton_le_offsets b x _
      (fun q => add_nonneg (Crude.singletIn_nonneg _ q _ g) (Crude.singletIn_nonneg _ q _ g))
  have hsite_sum :
      (∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) ≤
        (6 * (Fintype.card (boxOffsets b) : ℝ)) * K_off := by
    refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hsite_pt x) (sq_nonneg (ϕ x))).trans ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have ha_each : ∀ a : Fin Dim.d3.toNat,
        (∑ x : Sites .d3 L, ∑ i : boxOffsets b,
          ϕ x ^ 2 * (singletIn (x + Plaquette.toTorus (Pi.single a (1 : ℤ)))
              (x + Plaquette.toTorus (boxOffsetVec b i)) (fun η => η x = none) g +
           singletIn (x + Plaquette.toTorus (Pi.single a (-1 : ℤ)))
              (x + Plaquette.toTorus (boxOffsetVec b i)) (fun η => η x = none) g)) ≤
        (Fintype.card (boxOffsets b) : ℝ) * (2 * K_off) := by
      intro a
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun _ : boxOffsets b => 2 * K_off) fun i _ => ?_).trans
        (le_of_eq ?_)
      · simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        have hp := sum_phi_sq_singletIn_offsets_le hLb A hr hR hlip0 ϕ hsupp hlip
          (Pi.single a (1 : ℤ)) (boxOffsetVec b i)
          (hunit_bound a 1 (Or.inl rfl)) (boxOffsetVec_bound b i) g
        have hm := sum_phi_sq_singletIn_offsets_le hLb A hr hR hlip0 ϕ hsupp hlip
          (Pi.single a (-1 : ℤ)) (boxOffsetVec b i)
          (hunit_bound a (-1) (Or.inr rfl)) (boxOffsetVec_bound b i) g
        linarith
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun a _ => ha_each a).trans (le_of_eq ?_)
    have hcard3 : Fintype.card (Fin Dim.d3.toNat) = 3 := rfl
    simp only [Finset.sum_const, Finset.card_univ, hcard3, nsmul_eq_mul]
    ring
  have hcard := boxOffsets_card_le hb
  have hsite : (∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 ≤
      (6 * 27 * 4 ^ 5 * (24 * 76 ^ 2)) * (l : ℝ) ^ 2 * E := by
    have hnum : (∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) ≤
        (6 * (27 * (b : ℝ) ^ 3)) * ((24 * 76 ^ 2 * (b : ℝ) ^ 2) * E) :=
      hsite_sum.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcard (by norm_num))
        hK_le hK_off (by positivity))
    calc
      (∑ x : Sites .d3 L, ϕ x ^ 2 * siteNeighborSinglets l x g) / (l : ℝ) ^ 3 ≤
          ((6 * (27 * (b : ℝ) ^ 3)) * ((24 * 76 ^ 2 * (b : ℝ) ^ 2) * E)) / (l : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (6 * 27 * 4 ^ 5 * (24 * 76 ^ 2)) * (l : ℝ) ^ 2 * E := by
        dsimp only [b]; push_cast
        field_simp [hl_pos.ne']
  linarith

end BallSingletSums

end WeakExchange.FixedMarks
