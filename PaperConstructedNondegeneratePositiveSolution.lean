import ConstructedNondegenerateMatrix
import ConstructedNondegeneratePositiveSolution
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperUniqueReducedZeroFamilyAPI
import PaperCentersActualPositivePDE

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Residual CenterSelection
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A uniform lower bound for the actual corrected V at every center of
any given C1 family. No new family or positive-solution premise is used. -/
theorem chosen_C1_family_center_V_positive {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hCg : 0 ≤ Cg) (hm : 2 < m) (hη : 0 < η) (hM : 0 < Ccorr)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) :
    ∃ P b : ℝ, 0 < P ∧ 0 < b ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualC1ReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        b ≤ (a.d t).sumV ((a.d t).ξ i)+(a.a t).ψ ((a.d t).ξ i) := by
  let b₀ : ℝ := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb₀ : 0 < b₀ := Real.exp_pos _
  obtain ⟨Pc,hPc,hsmall⟩ := actual_concentration_contraction_threshold
    (D := 0) (C₀ := 1) hk₀ hk hη hM le_rfl zero_lt_one
  let P := max Pc (max 2 (max (2/k₀) (2*(Cg+1)/b₀)))
  refine ⟨P,b₀/2,hPc.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p hp a t i
  let d := a.d t
  have hd : d.p = p := a.hdp t
  have hp2 : 2 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hpq : 2/k₀ ≤ p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpbound : 2*(Cg+1)/b₀ ≤ p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hq2 : 2 ≤ d.κ*d.p := by
    rw [hd]
    have hh := (div_le_iff₀ hk₀).mp hpq
    have hh' := mul_le_mul_of_nonneg_right d.hκ.1 hp0.le
    nlinarith
  have hkpos : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hlam : 0 ≤ concentrationRate d.κ := by unfold concentrationRate; positivity
  have hB : b₀ ≤ amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1) :=
    ((uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2 d.p d.κ
      (concentrationRate d.κ) (d.z i).1 (by simpa only [hd] using hp2)
      hq2 d.hκ hlam (d.hz i).1).2
  have hε1 : Real.exp (-(d.p*concentrationRate d.κ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (by linarith [d.hp]) hlam)
  have hrpow : (Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le hε1 (by linarith)
  have hrem := d.hrem i (d.ξ i) (mem_ball_self (by positivity))
  have hremV : |localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i (d.ξ i)| ≤ Cg/p := by
    have hbnd : Cg*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p ≤ Cg/p := by
      have hmulp : Cg*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) ≤ Cg := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow hCg
      rw [hd]
      exact div_le_div_of_nonneg_right (by simpa only [hd] using hmulp) hp0.le
    have hh : |localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i (d.ξ i)| ≤
        Cg*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
      linarith only [hrem,abs_nonneg
        (localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i (d.ξ i))]
    exact hh.trans hbnd
  have hx : d.ξ i ∈ closure Ω := subset_closure
    (hinside d.ξ d.hξ i (mem_ball_self (by positivity)))
  have hcpoint : |closedDatumExtension (a.z t).2 (d.ξ i)| ≤ Ccorr*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
    have hh := (a.z t).2.norm_coe_le_norm ⟨d.ξ i,hx⟩
    have hh' : |closedDatumExtension (a.z t).2 (d.ξ i)| ≤ ‖(a.z t).2‖ := by
      simpa only [closedDatumExtension_apply _ _ hx,Real.norm_eq_abs] using hh
    have hs:= (a.a t).small
    rw [(a.ha t).1,(a.ha t).2.1,closedDatum_starGauge_one hb,closedDatum_starGauge_one hb] at hs
    exact hh'.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hs)
  have hcsmall : |closedDatumExtension (a.z t).2 (d.ξ i)| ≤ 1/p := by
    apply hcpoint.trans
    simpa only [hd] using (hsmall p d.κ ((le_max_left _ _).trans hp) d.hκ).2.1
  have ht : (Cg+1)/p ≤ b₀/2 := by
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hb₀).mp hpbound
    nlinarith
  rw [(a.ha t).2.1]
  change b₀/2 ≤ d.sumV (d.ξ i)+closedDatumExtension (a.z t).2 (d.ξ i)
  rw [actual_background_center_V]
  have hrlo := (abs_le.mp hremV).1
  have hclo := (abs_le.mp hcsmall).1
  have heq : Cg/p+1/p=(Cg+1)/p := by ring
  linarith


/-- The selected zero-multiplier solution in the original C1 family is
strictly positive and solves the untruncated Dirichlet system. -/
theorem chosen_C1_family_zero_multiplier_positive {N:ℕ} [NeZero N] {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    (hconn:IsPreconnected Ω)
    {k₀ k₁ ρ H Cg m η Ccorr C:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    (hm:2 < m) (hη:0 < η) (hCc:0 < Ccorr)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) :
    ∃P:ℝ,0 < P ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀t:Icc k₀ k₁×K,(∀j,(A.a t).c j=0) →
      let U:=fun x=>(A.d t).sumU x+(A.a t).φ x
      let V:=fun x=>(A.d t).sumV x+(A.a t).ψ x
      ContDiffOn ℝ 2 U Ω ∧ContDiffOn ℝ 2 V Ω ∧
      (∀x∈Ω,0 < U x ∧0 < V x) ∧
      (∀x∈closure Ω,0 ≤ U x ∧0 ≤ V x) ∧
      EqOn U (fun _=>0) (frontier Ω) ∧EqOn V (fun _=>0) (frontier Ω) ∧
      IsH01Poisson Ω (fun x=>(V x)^p) U ∧
      IsH01Poisson Ω (fun x=>(U x)^((t.1:ℝ)*p)) V ∧
      ∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
        -Laplacian.laplacian V x=(U x)^((t.1:ℝ)*p) := by
  obtain ⟨P,b,hP,hbpos,hcenter⟩:=chosen_C1_family_center_V_positive
    (C:=C) (χ:=χ) hk₀ hk hρ hH hCg hm hη hCc hinside
  refine ⟨P,hP,?_⟩
  intro p hp A t hc
  obtain ⟨hU2,hV2,hnon,hzero,hPDE⟩:=actual_correction_zero_multiplier_pde hχ hnear (A.a t) hc
  have hx:(A.d t).ξ (0:Fin N)∈Ω:=hinside _ (A.d t).hξ 0 (mem_ball_self (by positivity))
  have hne:∃x∈Ω,0 < ((A.d t).sumU x+(A.a t).φ x)+((A.d t).sumV x+(A.a t).ψ x):=by
    refine ⟨(A.d t).ξ 0,hx,?_⟩
    have hh:=hcenter p hp A t 0
    have hu:=(hnon _ (subset_closure hx)).1
    linarith
  have hpos:=nontrivial_nonnegative_lane_emden_positive hΩ hconn
    (zero_lt_one.trans (A.d t).hp) (zero_lt_one.trans (A.d t).hq) hU2 hV2
    (fun x hx=>(hnon x (subset_closure hx)).1)
    (fun x hx=>(hnon x (subset_closure hx)).2)
    (fun x hx=>(hPDE x hx).1) (fun x hx=>(hPDE x hx).2) hne
  refine ⟨hU2,hV2,hpos,hnon,(A.a t).correctedU_zero,(A.a t).correctedV_zero,?_,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ (A.a t).poissonU
    intro x hx
    simp only [hc,zero_mul,Finset.sum_const_zero,add_zero,
      max_eq_left (hnon x (subset_closure hx)).2,A.hdp]
  · apply isH01Poisson_source_congr hΩ (A.a t).poissonV
    intro x hx
    simp only [hc,zero_mul,Finset.sum_const_zero,add_zero,
      max_eq_left (hnon x (subset_closure hx)).1,A.hdp,A.hdk]
  · simpa only [A.hdp,A.hdk] using hPDE

end PlanarArxiv.Construction
