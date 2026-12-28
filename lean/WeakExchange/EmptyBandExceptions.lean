-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EmptyBand
public import WeakExchange.RegularCell
import Mathlib

/-! # Full cells next to the non-full region

With the actual attenuated collar weight, cancellation holds off the
exterior strip and the cell faces. The same decomposition, with empty
regular part, gives a volume bound without the non-antipodal condition.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.EmptyBand
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState TruncatedPair
open HotCubes HotNearQ
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N H S₀ : Region .d3 L}
  {u : Spinor} {n : Sites .d3 L → Fin 3 → ℝ} {x y : Sites .d3 L}

private lemma scale_two (hζ : 0 < ζ) (hz : ζ ≤ 1/200) (hrζ : 2/ζ ≤ R) : 2 ≤ R :=
  le_trans ((le_div_iff₀ hζ).mpr (by linarith)) hrζ

lemma phi_exterior (hi : I.Nonempty) (hx : x ∈ Iᶜ) (R w : ℝ) (N : Region .d3 L) :
    collarPhi R w I N x = keepWeight R w I N x := by
  simp only [collarPhi,ite_eq_left hx,intDist_eq hi,g_eq]
  rfl

private lemma far_neighbor (K : Cells .d3 L R w) (z : Sites .d3 L)
    (hζ : 0 < ζ) (hrζ : 2/ζ ≤ R) (hx : x ∈ farBox K I ζ z)
    (hadj : torusMaxDist x y ≤ 1) : y ∈ Iᶜ := by
  have ha := (Finset.mem_inter.mp (farBox_away K I ζ z hx)).2
  refine Finset.mem_compl.mpr fun hy => ?_
  have hd := (Finset.mem_filter.mp ha).2 y hy
  have he : (torusMaxDist x y : ℝ) ≤ 1 := Nat.cast_le_one.mpr hadj
  linarith [(div_le_iff₀ hζ).mp hrζ]

/-- The cutoff and the retained weight have bounded scaled differences
on every bond starting in the far set, even across a cell face. -/
lemma cutoff_gradient (K : Cells .d3 L R w) (z : Sites .d3 L)
    (hR : 0 < R) (hw : 2 ≤ w) (hζ : 0 < ζ) (hrζ : 2/ζ ≤ R) (hi : I.Nonempty)
    (S₀ N : Region .d3 L) (hx : x ∈ farBox K I ζ z) (hadj : torusMaxDist x y ≤ 1) :
    let φ := interiorCutoff R S₀ * collarPhi R w I N
    |R * (φ y - φ x)| ≤ 8 := by
  have he : x ∈ Iᶜ := (Finset.mem_filter.mp
    (Finset.mem_inter.mp (farBox_subset K I ζ z hx)).2).1
  have he' := far_neighbor K z hζ hrζ hx hadj
  dsimp only [Pi.mul_apply]
  rw [abs_mul,abs_of_pos hR,abs_sub_comm,phi_exterior hi he,phi_exterior hi he',
    interiorCutoff_eq_globalChiS,interiorCutoff_eq_globalChiS]
  have hp := abs_mul_sub_mul_le_of_Icc (globalChiS_mem_Icc R S₀ x)
    (keepWeight_mem_Icc R w I N y) (a₂ := globalChiS R S₀ y) (b₁ := keepWeight R w I N x)
  refine (mul_le_mul_of_nonneg_left hp hR.le).trans ?_
  rw [mul_add]
  exact (add_le_add (globalChiS_lipschitz_step hR S₀ hadj)
    (keepWeight_lipschitz_global hR hw I N hadj)).trans (by linarith [Real.pi_lt_four])

variable (K : Cells .d3 L R w) (z : Sites .d3 L)

/-- Sites of the slice that are separated from both thin shells. -/
def core (K : Cells .d3 L R w) (I : Region .d3 L) (z : Sites .d3 L) :=
  slice I K z \ (shell K I z 0 5 ∪ cellFaceShell K 3 z)

lemma core_depth (hr : 0 < R) (hx : x ∈ core K I z) : 5 < rescaledDist R I x := by
  obtain ⟨hs,ho⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hs
  refine lt_of_not_ge fun h => ho (Finset.mem_union_left _ (Finset.mem_filter.mpr ?_))
  exact ⟨hk,Finset.mem_compl.mp (Finset.mem_filter.mp he).1,rescaledDist_nonneg hr I x,h⟩

lemma core_subset (hr : 0 < R) (hz : ζ ≤ 1/200) : core K I z ⊆ farBox K I ζ z := by
  intro x hx
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1
  refine Finset.mem_inter.mpr ⟨hk,Finset.mem_inter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1,?_⟩,he⟩⟩
  intro ht
  obtain ⟨v,hv,hxv⟩ := (Finset.mem_filter.mp ht).2
  have hd : rescaledDist R I x ≤ (7/2)*ζ :=
    (div_le_iff₀ hr).mpr ((Nat.cast_le.mpr (distSet_le_of_mem x hv)).trans hxv)
  linarith [core_depth K z hr hx]

private lemma one_on_core (hR : 1 ≤ R) (hN : Disjoint (K.box z) N)
    (hx : x ∈ core K I z) (hadj : torusMaxDist x y ≤ 1) :
    gWeight R N y = 1 := by
  obtain ⟨hs,ho⟩ := Finset.mem_sdiff.mp hx
  have ha : x ∈ away .d3 (3*R) (K.box z)ᶜ := by
    by_contra hn
    exact ho (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hs).1,hn⟩))
  refine gWeight_eq_one_of_far (zero_lt_one.trans_le hR) fun v hv => ?_
  have hvc : v ∈ (K.box z)ᶜ :=
    Finset.mem_compl.mpr fun hk => Finset.disjoint_left.mp hN hk hv
  have hd := (Finset.mem_filter.mp ha).2 v hvc
  have ht : (torusMaxDist x v : ℝ) ≤ (torusMaxDist x y : ℝ) + torusMaxDist y v := by
    exact_mod_cast GluePrice.torusMaxDist_triangle x y v
  linarith [show (torusMaxDist x y : ℝ) ≤ 1 from Nat.cast_le_one.mpr hadj]

/-- A hot-boundary point is at most one lattice step from the interior.
The depth-five strip also allows one step from the start of the bond. -/
lemma cutoff_one_of_deep (hR : 2 ≤ R) (hd : 5 < rescaledDist R I x)
    (hadj : torusMaxDist x y ≤ 1) (q : ℕ) (H : Region .d3 L) :
    interiorCutoff R (hotBoundary .d3 R q Iᶜ H) y = 1 := by
  have hr : 0 < R := by linarith
  let S₀ := hotBoundary .d3 R q Iᶜ H
  have hfar (v) (hv : v ∈ S₀) : 4*R ≤ (torusMaxDist y v : ℝ) := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (hotBoundary_subset_rim R q Iᶜ H hv)
    obtain ⟨hprod,he'⟩ := Finset.mem_filter.mp he
    have hI : e.2 ∈ I := by simpa only [compl_compl] using (Finset.mem_product.mp hprod).2
    have ht : distSet x I ≤ 1 + (torusMaxDist y e.1 + 1) :=
      (distSet_le_of_mem x hI).trans ((GluePrice.torusMaxDist_triangle x y e.2).trans
        (Nat.add_le_add hadj ((GluePrice.torusMaxDist_triangle y e.1 e.2).trans
          (Nat.add_le_add_left (torusMaxDist_le_one_of_adj he') _))))
    have ht' : (distSet x I : ℝ) ≤ 1 + ((torusMaxDist y e.1 : ℝ) + 1) := by
      exact_mod_cast ht
    have hd' : 5 * R < (distSet x I : ℝ) := (lt_div_iff₀ hr).mp hd
    linarith
  have hv : 4 ≤ scaledHotDist R S₀ y := by
    unfold scaledHotDist
    by_cases hs : S₀.Nonempty
    · rw [ite_eq_left hs,le_div_iff₀ hr]
      obtain ⟨v,hv,he⟩ := Whitney.exists_mem_torusDist hs y
      rw [he]
      exact hfar v hv
    · rw [ite_eq_right hs]
  change interiorCutoff R S₀ y = 1
  unfold interiorCutoff interiorAngle
  rw [clampUnit_of_nonpos (by linarith),zero_pow (by norm_num),mul_zero,Real.cos_zero]

lemma outside_core_volume (hR : 1 ≤ R) (hw : 24 ≤ w) (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hplanes : ∀ c : Sites .d3 L, ∀ j, ((planes .d3 I (cube q c) j).card : ℝ) ≤ 10) :
    vol .d3 R (slice I K z \ core K I z) ≤ 711*w^2 := by
  have hr := zero_lt_one.trans_le hR
  have hp : 0 < w := by linarith
  have hk : K.k ≤ q := by
    exact_mod_cast (show (K.k : ℝ) ≤ q by nlinarith [K.size.2])
  let A := shell K I z 0 5
  let B := cellFaceShell K 3 z
  have hsub : slice I K z \ core K I z ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hs,hc⟩ := Finset.mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hc (Finset.mem_sdiff.mpr ⟨hs,h⟩)
  have hc : ((slice I K z \ core K I z).card : ℝ) ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have ha := shell_vol K z hR hw h2q hq hplanes (a := 0) (b := 5)
    le_rfl (by norm_num) (by linarith)
  have hb := vol_cell_faceShell_le hr hp.le (by norm_num : (0:ℝ) ≤ 3) K (by omega) z
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ R^3)).trans ?_
  rw [add_div]
  refine (add_le_add ha hb).trans ?_
  have h₁ : 1/R ≤ 1 := div_le_self zero_le_one hR
  norm_num [Dim.toNat] at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg w),sq_nonneg w]

private lemma core_weights (hR : 2 ≤ R) (hζ : 0 < ζ) (hz : ζ ≤ 1/200)
    (hrζ : 2/ζ ≤ R) (hi : I.Nonempty) (hN : Disjoint (K.box z) N)
    (q : ℕ) (H : Region .d3 L) (hx : x ∈ core K I z) (he : torusMaxDist x y ≤ 1) :
    let φ := interiorCutoff R (hotBoundary .d3 R q Iᶜ H) * collarPhi R w I N
    gWeight R N y = 1 ∧ φ y = keepWeight R w I N y := by
  have hr : 0 < R := by linarith
  have hy := far_neighbor K z hζ hrζ (core_subset K z hr hz hx) he
  refine ⟨one_on_core K z (by linarith) hN hx he,?_⟩
  rw [Pi.mul_apply,cutoff_one_of_deep hR (core_depth K z hr hx) he,one_mul,phi_exterior hi hy]

private lemma mixed_scalar {t a ρ D C F J P P' E M X U B V : ℝ}
    (hw : 0 < w) (ht : 0 < t) (ha : 0 ≤ a) (hr : 0 ≤ ρ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hf : F ≤ J + w)
    (hj : J ≤ (-a*P + ρ*X*(3*(2/w)^2))/t + (-a*P' + ρ*U*(3*8^2))/t)
    (he : E ≤ P+B) (hm : M ≤ 3*X*(C/w^2) + 3*B*C)
    (hp : 0 ≤ P') (hx : X/t ≤ w^3) (hu : U ≤ B) (hb : B/t ≤ 711*V) (hv : w ≤ V) :
    F + (a*E/t + D/t*(9*M)) ≤
      (1 + 12*ρ + 27*D*C + 711*(a + 192*ρ + 27*D*C))*V := by
  have hJ : J ≤ -(a*P/t) + 12*ρ*w + 192*ρ*(B/t) := by
    refine hj.trans ?_
    calc
      _ = -(a*P/t) + (12*ρ/w^2)*(X/t) + (-a*P' + 192*ρ*U)/t := by ring
      _ ≤ -(a*P/t) + (12*ρ/w^2)*w^3 + (192*ρ*B)/t := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity)))
          (div_le_div_of_nonneg_right ?_ ht.le)
        rw [neg_mul]
        exact (add_le_of_nonpos_left (neg_nonpos.mpr (mul_nonneg ha hp))).trans
          (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = _ := by field_simp
  have hE : a*E/t ≤ a*P/t + a*(B/t) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) ht.le).trans_eq (by ring)
  have hM : D/t*(9*M) ≤ 27*D*C*w + 27*D*C*(B/t) := by
    calc
      _ ≤ D/t*(9*(3*X*(C/w^2) + 3*B*C)) := by gcongr
      _ = (27*D*C/w^2)*(X/t) + 27*D*C*(B/t) := by ring
      _ ≤ (27*D*C/w^2)*w^3 + 27*D*C*(B/t) := by gcongr
      _ = _ := by field_simp
  have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1 + 12*ρ + 27*D*C)
  have h₂ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a + 192*ρ + 27*D*C)
  linarith only [hf,hJ,hE,hM,h₁,h₂]

def exceptionFactor : ℝ :=
  1 + 12*rhoStarConst .d3 + 27*densityCap .d3*edgeCap .d3 +
    711*(exchangeDensity 3 + 192*rhoStarConst .d3 + 27*densityCap .d3*edgeCap .d3)

lemma exceptionFactor_pos : 0 < exceptionFactor := by
  have ha : 0 < exchangeDensity 3 := Sec1.exchangeDensity_pos .d3
  have hr := Sec1.rhoStarConst_pos .d3
  have hd := densityCap_pos .d3
  have hc := edgeCap_pos .d3
  unfold exceptionFactor
  positivity

private lemma split_bulk {G Y : Region .d3 L} (hG : G ⊆ Y) (φ : Sites .d3 L → ℝ) (R : ℝ) :
    targetBulkEnergy .d3 R φ Y = targetBulkEnergy .d3 R φ G +
      targetBulkEnergy .d3 R φ (Y \ G) := by
  unfold targetBulkEnergy
  rw [add_comm (_ / _) (_ / _),← add_div,Finset.sum_sdiff hG]

omit [NeZero L] in
private lemma split_edges {G Y : Region .d3 L} (hG : G ⊆ Y) (R w : ℝ)
    (I N : Region .d3 L) (u : Spinor) (n : Sites .d3 L → Fin 3 → ℝ) :
    edgeSum R w I N u n Y = edgeSum R w I N u n G + edgeSum R w I N u n (Y \ G) := by
  unfold edgeSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [add_comm,Finset.sum_sdiff hG]

/-- Bulk and sea terms cancel on G. Both gradients can be charged at
their global rates on all remaining sites of the slice. -/
private lemma mixed_balance {Y G : Region .d3 L} {F V : ℝ}
    (hr : 0 < R) (hw : 0 < w) (φ : Sites .d3 L → ℝ) (u : Spinor)
    (n : Sites .d3 L → Fin 3 → ℝ) (hY : Y ⊆ slice I K z) (hG : G ⊆ Y)
    (hf : F ≤ targetBulkEnergy .d3 R φ Y + w)
    (ha : ∀ x ∈ Y, ∀ a : Fin Dim.d3.toNat, |R * (φ (x + Pi.single a 1) - φ x)| ≤ 8)
    (he : ∀ x ∈ G, φ x ^ 2 + (seaWeightOne R w (blochVec u) I N n x)^2 = 1)
    (hg : ∀ x ∈ G, ∀ a : Fin Dim.d3.toNat, |R * (φ (x + Pi.single a 1) - φ x)| ≤ 2/w)
    (hc : ∀ x ∈ slice I K z, ∀ a : Fin Dim.d3.toNat,
      sideBond R w u I N n x (x + Pi.single a 1) ≤ edgeCap .d3)
    (hd : ∀ x ∈ G, ∀ a : Fin Dim.d3.toNat,
      sideBond R w u I N n x (x + Pi.single a 1) ≤ edgeCap .d3 / w^2)
    (hb : vol .d3 R (slice I K z \ G) ≤ 711*V) (hv : w ≤ V) :
    F + localSea K I N u n z ≤ exceptionFactor*V := by
  have hs := hG.trans hY
  have hvol := partition_volume (U := collarOmegaE R w I N) hs
    (fun x => seaWeightOne_mem_Icc R w (blochVec u) I N n x) he
  have hj := (split_bulk hG φ R).trans_le (add_le_add (gradient_cap φ hr hg)
    (gradient_cap (Y := Y \ G) φ hr (fun x hx => ha x (Finset.mem_sdiff.mp hx).1)))
  have hm := (split_edges hs R w I N u n).trans_le (add_le_add (all_edges_cap u n G hd)
    (all_edges_cap u n (slice I K z \ G) (fun x hx => hc x (Finset.mem_sdiff.mp hx).1)))
  have hu : Y \ G ⊆ slice I K z \ G := by
    intro x hx
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hY hy,hn⟩
  exact mixed_scalar hw (by positivity : 0 < R^3) (Sec1.exchangeDensity_pos .d3).le
    (Sec1.rhoStarConst_pos .d3).le (densityCap_pos .d3).le (edgeCap_pos .d3).le
    hf hj hvol hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (box_mass K (z := z) hr (hs.trans Finset.inter_subset_left))
    (Nat.cast_le.mpr (Finset.card_le_card hu)) hb hv

private lemma slice_bond_cap (hR : 1 ≤ R) (hw : 24 ≤ w) (hz : ζ ≤ 1/200)
    (hu : sq2 u = 1) (hn : ∀ v, vecNormSq (n v) = 1)
    (hdir : ∀ v ∈ farBox K I ζ z, ∀ a : Fin Dim.d3.toNat, FieldControl R w I N n v a)
    (hx : x ∈ slice I K z) (a : Fin Dim.d3.toNat) :
    sideBond R w u I N n x (x + Pi.single a 1) ≤ edgeCap .d3 := by
  by_cases ht : x ∈ thicken .d3 ((7/2)*ζ*R) I
  · rw [edge_of_shallow hR hw hz ht]
    exact (edgeCap_pos _).le
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hx
  have hy : x ∈ farBox K I ζ z := Finset.mem_inter.mpr
    ⟨hk,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1,ht⟩,he⟩⟩
  exact (Side.bond_cap_field hR hw (hdir x hy a) hu hn).1

variable {μ ς : ℝ} {kc : ℕ}

/-- Surface-order price for a full cell disjoint from the non-full
region, without restrictions on the hot cubes or neighboring cells.
The non-antipodal condition only concerns starts in the far set. -/
theorem exceptional_price (hw : 24 ≤ w) (hζ : 0 < ζ) (hz : ζ ≤ 1/200)
    (hrζ : 2/ζ ≤ R) (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hplanes : ∀ c : Sites .d3 L, ∀ j, ((planes .d3 I (cube q c) j).card : ℝ) ≤ 10)
    (hi : I.Nonempty) (hN : Disjoint (K.box z) N) (H : Region .d3 L)
    (p : Pair .d3 L) (hu : sq2 u = 1)
    (hdir : ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d3.toNat,
      FieldControl R w I N (collarTexDir I (kernel ς kc I) p u) x a)
    (hgp : ∀ x ∈ farBox K I ζ z, gpWeight w (blochVec u)
      (collarTexDir I (kernel ς kc I) p u) x = 1)
    (hf : let S₀ := hotBoundary .d3 R q Iᶜ H
          farPrice R μ (retained R w ς kc I N S₀ p) (farBox K I ζ z) ≤
            targetBulkEnergy .d3 R (interiorCutoff R S₀ * collarPhi R w I N)
              (farBox K I ζ z) + w) :
    cellPrice K μ ς ζ kc I N (hotBoundary .d3 R q Iᶜ H) p u z ≤ exceptionFactor*w^2 := by
  have hR₂ := scale_two hζ hz hrζ
  have hR : 1 ≤ R := by linarith
  have hr := zero_lt_one.trans_le hR
  have hp : 0 < w := by linarith
  let S₀ := hotBoundary .d3 R q Iᶜ H
  let φ := interiorCutoff R S₀ * collarPhi R w I N
  let n := collarTexDir I (kernel ς kc I) p u
  have hn : ∀ v, vecNormSq (n v) = 1 := collarTexDir_norm_sq I (kernel ς kc I) p hu
  have hG := core_subset K z hr hz
    (I := I)
  have hwgt (x) (hx : x ∈ core K I z) (y) (he : torusMaxDist x y ≤ 1) :
      gWeight R N y = 1 ∧ φ y = keepWeight R w I N y :=
    core_weights K z hR₂ hζ hz hrζ hi hN q H hx he
  have hself (x) (hx : x ∈ core K I z) :=
    hwgt x hx x (by rw [torusMaxDist_self']; decide)
  refine mixed_balance K z hr hp φ u n (farBox_subset K I ζ z) hG hf
    (fun x hx a => cutoff_gradient K z hr (by linarith) hζ hrζ hi S₀ N hx
      (torusMaxDist_add_single_le_one x a)) ?_ ?_
    (fun _ hx a => slice_bond_cap K z hR hw hz hu hn hdir hx a) ?_
    (outside_core_volume K z hR hw h2q hq hplanes) (by nlinarith)
  · intro x hx
    rw [(hself x hx).2]
    exact keepWeight_sq_add_seaWeightOne_sq_eq_one hp (hself x hx).1 (hgp x (hG hx))
  · intro x hx a
    have he := torusMaxDist_add_single_le_one x a
    have hy := hwgt x hx _ he
    rw [hy.2,(hself x hx).2,abs_mul,abs_of_pos hr,abs_sub_comm]
    refine (keepWeight_lipschitz_good hr hp I N he (hself x hx).1 hy.1).trans ?_
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [Real.pi_lt_four]
  · intro x hx a
    have hy := hwgt x hx _ (torusMaxDist_add_single_le_one x a)
    exact (Side.bond_cap_field hR hw (hdir x (hG hx) a) hu hn).2
      ⟨(hself x hx).1,hy.1,hgp x (hG hx)⟩

/-- Volume-order price for any cell, including the antipodal and adjacent-bad
cases. The cutoff set is arbitrary and no plane count is required. -/
theorem crude_price (hw : 24 ≤ w) (hζ : 0 < ζ) (hz : ζ ≤ 1/200) (hrζ : 2/ζ ≤ R)
    (hi : I.Nonempty) (S₀ : Region .d3 L) (p : Pair .d3 L) (hu : sq2 u = 1)
    (hdir : ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d3.toNat,
      FieldControl R w I N (collarTexDir I (kernel ς kc I) p u) x a)
    (hf : farPrice R μ (retained R w ς kc I N S₀ p) (farBox K I ζ z) ≤
      targetBulkEnergy .d3 R (interiorCutoff R S₀ * collarPhi R w I N)
        (farBox K I ζ z) + w) :
    cellPrice K μ ς ζ kc I N S₀ p u z ≤ exceptionFactor*w^3 := by
  have hR : 1 ≤ R := by linarith [scale_two hζ hz hrζ]
  have hr := zero_lt_one.trans_le hR
  have hp : 0 < w := by linarith
  let φ := interiorCutoff R S₀ * collarPhi R w I N
  let n := collarTexDir I (kernel ς kc I) p u
  have hn : ∀ v, vecNormSq (n v) = 1 := collarTexDir_norm_sq I (kernel ς kc I) p hu
  have hb : vol .d3 R (slice I K z \ ∅) ≤ 711*w^3 := by
    rw [Finset.sdiff_empty]
    have ht : vol .d3 R (slice I K z) ≤ w^3 := box_mass K hr Finset.inter_subset_left
    linarith only [ht,pow_nonneg hp.le 3]
  have hv : w ≤ w^3 := le_self_pow₀ (by linarith) (by decide)
  refine mixed_balance K z hr hp φ u n (farBox_subset K I ζ z) (Finset.empty_subset _) hf
    (fun x hx a => cutoff_gradient K z hr (by linarith) hζ hrζ hi S₀ N hx
      (torusMaxDist_add_single_le_one x a)) ?_ ?_
    (fun _ hx a => slice_bond_cap K z hR hw hz hu hn hdir hx a) ?_ hb hv
  all_goals simp

end WeakExchange.EmptyBand
