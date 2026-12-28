-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SmoothBudget
import Mathlib

/-! # Insert the aggregate bad-charge comparison into the main proof -/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Exterior
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb Filter Topology

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w b η τ C₂ : ℝ}
    {u : Sites d L → Kind} {f : Wave d L}

set_option maxHeartbeats 750000 in
theorem join_budget :
    ∃ B' C' : ℝ, 0 < B' ∧ 0 < C' ∧
    ∀ {L q l N M r : ℕ} [NeZero L] [NeZero N] (D : Grid .d3 L q)
      {R w J b τ η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cred : ℝ}
      {u : Sites .d3 L → Kind} {g : Wave .d3 L} (K : Cells .d3 L R w) (W : Window)
      (π : Law (Region .d3 L)) (X : Outside.Sample l N (Outside.nonVoidZone .d3 L q u) g),
      0 < J → R = polaronR .d3 (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) →
      0 ≤ b → 0 ≤ η → 2*η ≤ b → δ₁ ≤ b → 0 ≤ a' → 0 ≤ c' → 0 ≤ Cw → 0 ≤ ε →
      a ≤ C₁ → c ≤ Cw/2 → a'*(1+B') ≤ C₁ → a'*C'*3^Dim.d3.toNat+c' ≤ Cw/2 → 10 ≤ r → r+10 ≤ M →
      D.allowed J b M u g → nsq g = 1 →
      let O := outerRegion .d3 L q u r
      let U := hotCore .d3 L q M R C₂ u g r
      let β := beta q l N K τ η u g
      SpinLabelLaw D (fun _ => K) J b η (C₂+1) 1 δ₁ δ₂ M u g β X.ν X.raw (X.cut τ) →
      SurfaceLaw .d3 R w 10 q O π → (∀ I, 0 < π.weight I → I ⊆ thicken .d3 (2*(q:ℝ)) O) →
      Reduction D W J R m μ C₂ (redVolume Cred) (redBoundary Cred) δ ξ τ M r u g π X →
      SmoothCollar.Budget q K b a c β C₂ (R^2*m) (R^2*R^Dim.d3.toNat*p) ξ u g r π →
      (∀ i, Pair.Replacement W K μ η a' C₂ c' ε ξ q O π.complRegion (kept q U (X.cut τ i))) →
      ∃ z, RadiusCollarInput D W (fun _ => K) J b m p μ η 10 C₁ C₂ Cw
        (redVolume Cred) (redBoundary Cred) δ ε ξ ξ ξ M r u g β X.ν (X.cut τ) π z := by
  obtain ⟨B',C',hB',hC',hone⟩ := price_from_replacement .d3
  refine ⟨B',C',hB',hC',?_⟩
  intro L q l N M r _ _ D R w J b τ η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cred u g K W π X
    hJ hRJ hR hw h42 hb hη hηb hδb ha' hc' hcw hε hma hmc hoa hoc hr hrM hf hu O U β
    hσ hs hloc hred hg hrep
  unfold SmoothCollar.Budget at hg
  obtain ⟨z,hz,hpr⟩ := hone D K W π hR hw h42 hb hη (by linarith) hδb ha' hc' hε
    hr hrM hf hu hσ hrep
  let S := collarBoundary .d3 q O
  let s := (q:ℝ)/R
  let γ := stateGamma .d3 R C₂ q β g
  let χ := pairedCharge .d3 W (fun _ => K) η C₂ q X.ν (X.cut τ) β g
  have hsp : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hwp := zero_lt_one.trans_le hw
  have hnn := pairedCharge_nonneg (q := q) W hR D.positive (fun _ => K) η C₂
    X.ν (X.cut τ) hσ.beta_nonneg g
  have hf1 := fee_mono S hsp hwp hb hma hmc (by positivity)
    (g := fun z => min (γ z) (s^Dim.d3.toNat)) (g' := χ)
    (fun x => le_min (add_nonneg (hσ.beta_nonneg x) (le_max_left _ _)) (by positivity))
    (fun x => cap_le W K X.ν (X.cut τ) β hR hu x)
  have hf2 := fee_mono S hsp hwp hb hoa hoc (by positivity)
    (g := χ) (g' := χ) hnn (fun _ => le_rfl)
  refine ⟨z,hs,hloc,?_,?_,hz,?_⟩
  · dsimp only
    rw [hu,mul_one]
    refine le_trans ?_ hg
    simp only [collarPayment,χ,γ,β,S,O,s] at hf1 ⊢
    linarith only [hf1]
  · refine ⟨S,hotZone .d3 L q M R C₂ u g r,Finset.Subset.refl _,Finset.Subset.refl _,?_⟩
    unfold Reduction at hred
    simpa only [cost,Dim.toNat,show 3-2=1 from rfl,pow_one,S,O] using hred
  · dsimp only
    rw [hu,mul_one,add_assoc _ _ ((Cw/2/_)*_)]
    exact hpr.trans (add_le_add (add_le_add le_rfl hf2) le_rfl)

set_option maxHeartbeats 1600000 in
/-- The summed first-side payment can be inserted directly in the contour argument. -/
theorem package_of_budget {α : ℝ} {T : Balanced.ScaleTest} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : ScheduledEstimate α T) (hglue : SmoothCollar.BudgetEstimate) (hone : GridReplacement α) :
    Nonempty Section45Package := by
  have ha2 : 1/2 ≤ α := by norm_num [thetaVal] at hα; linarith
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets_with .d3 T
  obtain ⟨Cred,hCred,hsupply⟩ := supply_eventually
  obtain ⟨B',C',_,_,hjoin⟩ := join_budget
  obtain ⟨CII,hII,hshift⟩ := hfixed
  obtain ⟨Hm,hHm,hmany⟩ := hglue
  obtain ⟨Ho,_,hind⟩ := hone
  let H₀ := max (max Hm Ho) ((3:ℝ)^Dim.d3.toNat * H)
  have hH₀ : 1 ≤ H₀ := hHm.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨⟨b₀/2,cT,cp,10,H₀,1,redVolume Cred,redBoundary Cred,
    by positivity,by linarith,hcT,hcp,by norm_num,hH₀,zero_le_one,?_,?_,?_⟩⟩
  · have := Sec1.kappaConst_pos .d3
    unfold redVolume
    positivity
  · unfold redBoundary
    positivity
  intro C₂ hC₂
  have hC₂p : 0 < C₂ := zero_lt_one.trans_le (hH₀.trans hC₂)
  have hthr : (3:ℝ)^Dim.d3.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  obtain ⟨a,ha,hga⟩ := hmany C₂
    ((le_max_left Hm Ho).trans ((le_max_left _ _).trans hC₂))
  obtain ⟨a',ha',hoa⟩ := hind C₂ ((le_max_right Hm Ho).trans ((le_max_left _ _).trans hC₂))
  let C₁ := max (max a a') (a'*(1+B'))
  have h₁ : a ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h₁' : a' ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁,ha.trans h₁,?_⟩
  intro b hb hb' w hw
  have hb8 : b < 1/8 := by linarith
  have hw1 := (ha.trans h₁).trans hw
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb (by linarith)
  obtain ⟨ρg,ηg,hρg,hρg',hηg,hgt⟩ := hga b hb hb8 w (h₁.trans hw)
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hoa w (h₁'.trans hw)
  refine ⟨max ρ ρg,min (min ηT ηg) (min ηo (b/2)),lt_max_of_lt_left hρ,
    max_le hρ' hρg',by positivity,?_⟩
  intro η hη he
  obtain ⟨h₀,h₀'⟩ := le_min_iff.mp he
  obtain ⟨cc,S₀,hcc,hS₀,hbt'⟩ := hbt η w hη (le_min_iff.mp h₀).1 hw1
  obtain ⟨c,hc,hgc⟩ := hgt η hη (le_min_iff.mp h₀).2
  obtain ⟨c',hc',hoc⟩ := hot η hη (le_min_iff.mp h₀').1
  have hηb : 2*η ≤ b := by linarith [(le_min_iff.mp h₀').2]
  let Cw := max (max c c') (2 * max (c) (a'*C'*3^Dim.d3.toNat+c'))
  have hcw : c ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
  have hcw' : c' ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
  have hdprice : max c (a'*C'*3^Dim.d3.toNat+c') ≤ Cw/2 :=
    (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _)
  refine ⟨Cw,cc,S₀,hc.trans hcw,hcc,hS₀,?_⟩
  intro M hM S hS δ δ₁ δ₂ hδ hd1 hδ₁ hδ₂
  have hcS := hcw.trans ((le_max_right _ _).trans hS)
  have hcS' := hcw'.trans ((le_max_right _ _).trans hS)
  obtain ⟨ε,hε,hε1,hsl⟩ := choose_slack Cred hII hδ
  obtain ⟨δ',hd,hde,n,hn,hfixN⟩ := hshift ε hε
  obtain ⟨τ,hτ,hte,hcmp⟩ := hgc M hM S hcS ε hε
  obtain ⟨Ro,hRo,hrep⟩ := hoc S hcS' (δ/4) (by positivity)
  obtain ⟨hpass,hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  have hsupp := hsupply (S := S) hb hb8 hw1 hC₂p.le hII hη hδ (by linarith) hd
    (hde.trans hε1) hτ (hsl δ' τ hd hde hτ hte) (lt_min hδ₁ hb) hδ₂ hslow hstop hμ
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  obtain ⟨R₀,h₀R⟩ := eventually_atTop.1
    (((((((hsupp.and (hbt' n hn)).and hcmp).and (hfixN _ hpass hslow hs_top hstop hpow)).and
      (aligned_eventually hw0 hρ S)).and hsen).and
        (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0)))).and (eventually_ge_atTop Ro))
  refine ⟨max (max 1 (max (1/ρ) (1/ρg))) R₀,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro J hJ hlarge q hq hp hwid m hm ξ hξ
  let R := polaronR .d3 (4/J)
  obtain ⟨⟨⟨⟨⟨⟨⟨hE,hT⟩,hG⟩,hF⟩,hK⟩,hsR⟩,hWend⟩,hR⟩ := h₀R R ((le_max_right _ _).trans hlarge)
  have hR0 := hRo0.trans_le hR
  have hmin : max (1/ρ) (1/ρg) ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlarge)
  have hpo := hp.mono hR0.le (le_max_left _ _)
    ((div_le_iff₀' hρ).mp ((le_max_left _ _).trans hmin))
  have hpg := hp.mono hR0.le (le_max_right _ _)
    ((div_le_iff₀' hρg).mp ((le_max_right _ _).trans hmin))
  have hs1 : 1 ≤ s n R := by exact_mod_cast hRo.trans hsR
  let W : Window := ⟨n,s n R,hn,hs1,α,by linarith,hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hR0 n _
  have hsmall : S₀ ≤ (q:ℝ)/R := (le_max_left _ _).trans hwid.1
  have hwide : Cw ≤ (q:ℝ)/R := (le_max_right _ _).trans hwid.1
  have h1000 := (hc.trans hcw).trans hwide
  have hsmax : (q:ℝ)/R ≤ S := hwid.2
  have hRq : R ≤ (q:ℝ) := by have := (le_div_iff₀ hR0).mp h1000; nlinarith
  have h42 : 42*w*R ≤ (q:ℝ) := (le_div_iff₀ hR0).mp (by linarith)
  obtain ⟨hq2,hN,hdata⟩ := hE hJ rfl hm W rfl rfl ha2 h1000 hsmax
  obtain ⟨hgeo,hsup⟩ := hdata
  let x := ξ/4
  have hx : 0 < x := by unfold x; positivity
  have hcut := hrep R hR q hq2 hpo ⟨hcw'.trans hwide,hsmax⟩ W rfl rfl hsR
    (le_of_lt hWend) (μ R) (Balanced.balancedMu_pos .d3 hR0 _ _) hbal x hx
  filter_upwards [hT (μ R) W rfl rfl hα hbal q hq hsmall x hx, hsup x hx,
    hF W rfl rfl rfl rfl q hRq, hG hJ rfl hm q hq2 hpg ⟨hcw.trans hwide,hsmax⟩ hgeo x hx,
    hcut,eventually_ge_atTop 4] with L hbudget hsample hfx hcompare hreplace _
  intro _ hEven D h hh u g hg hf hu
  obtain ⟨K,hk,hk0⟩ := hK (by linarith) hsmax hpo D.divides
  obtain ⟨p,hp',hall⟩ := hsample D (hfx hEven D.divides) M
  obtain ⟨X,_,_,hσ,hradius⟩ := hall K u g hf hu
  let π := fun r : Radii M => law hq2 p (side R) (outerRegion .d3 L q u r.1)
  let β := beta q (side R) (readings R) K τ η u g
  let psite := pressure (energy .d3 J) (cutoff .d3 J (8*b)) m
  have hrg (r : Radii M) :
      ∃ z, RadiusCollarInput D W (fun _ => K) J b m psite (μ R) η 10 C₁ C₂ Cw
        (redVolume Cred) (redBoundary Cred) δ (δ/4) x x x M r.1 u g β X.ν (X.cut τ) (π r) z := by
    obtain ⟨hr,hr'⟩ := Finset.mem_Icc.mp r.2
    have hrM : r.1+10 ≤ M := by omega
    obtain ⟨hsurf,hlocal,hred⟩ := hradius r.1 hr hrM
    have hgl := hcompare hEven D K hk hk0 p hp' h hh u g hg hf hu r.1 hr hrM
    have hg : IsGridUnion (cornerTorusGrid .d3 L q) (outerRegion .d3 L q u r.1) :=
      cornerTorusGrid_isGridUnion .d3 D.divides (show outerCorners .d3 L q u r.1 ⊆
        corners .d3 L q from Finset.filter_subset _ _)
    have hrep' := hreplace hEven D.divides K hk hk0 p hp' hgeo.fine _ hg hsurf
    exact hjoin D K W (π r) X hJ rfl hR0 hw1 h42 hb.le hη.le hηb (min_le_right _ _)
      (by linarith : 0 ≤ a') (by linarith : 0 ≤ c') (by linarith : 0 ≤ Cw) (by positivity)
      h₁ ((le_max_left _ _).trans hdprice) (le_max_right _ _)
      ((le_max_right _ _).trans hdprice) hr hrM hf hu hσ hsurf hlocal hred hgl (fun i => hrep' _)
  choose z hz using hrg
  refine ⟨X.n,W,μ R,fun _ => K,(fun y => Period.budget y K W (μ R) η H cc q),β,X.ν,X.raw,X.cut τ,π,z,δ/4,x,x,x,x,
    by nlinarith [sq_nonneg δ],hx.le,hx.le,by unfold x; linarith,?_,relax_loss D K hR0 hσ,hz⟩
  exact hbudget K D hk0 C₂ hthr (Fin X.n)

end Exterior

open HubbardCoexistence HubbardFerro HubbardSurface

theorem three_dimensional_of_budget (hg : SmoothCollar.BudgetEstimate) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 := by
  obtain ⟨T,hT⟩ := Exterior.schedule_of_ratio
    Texture.fixed_at_ratio
  obtain ⟨P⟩ := Exterior.package_of_budget (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    hT hg (TruncatedPair.grid_replacement _)
  exact three_dimensional_of_sections P

end WeakExchange
