import RefinedNormalizedConfigurationEndpoint
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualWeightedForceComparison
import PaperRefinedActualNormalization
import PaperRefinedActualWeightedGreenStress
import RefinedNormalizedTargetError
import RefinedTwoScaleRates
import ReducedC1ConfigurationNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionCell ReducedC1
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual nonlinear force with the exact finite-exponent normalization. -/
def actualNormalizedForceConfiguration {N:ℕ} {Ω:Set E}
    (_hΩ:IsOpen Ω) (_hb:Bornology.IsBounded Ω)
    (_hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ ρ:ℝ) (hp:1<p) (hq:1<κ*p)
    (z:(Fin N→E)→Fin N→ℝ×ℝ) (U V:(Fin N→E)→E→ℝ)
    (ξ:Fin N→E) (i:Fin N) : E :=
  (exactOuterAlpha p κ (z ξ i).1 (z ξ i).2 hp hq *
    exactOuterBeta p κ (z ξ i).1 (z ξ i).2 hp hq)⁻¹ •
      (p^2 • nonlinearForce p (κ*p) (U ξ) (V ξ) (ξ i) (3*ρ))

def actualWeightedReducedConfiguration {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (z:(Fin N→E)→Fin N→ℝ×ℝ)
    (ξ:Fin N→E) (i:Fin N) : E :=
  canonicalWeightedReducedField hΩ hb hg ξ
    (fun j=>exactOuterAlpha p κ (z ξ j).1 (z ξ j).2 hp hq)
    (fun j=>exactOuterBeta p κ (z ξ j).1 (z ξ j).2 hp hq) i

/-- True full circle jets imply both exponential error scales for the
literal normalized force. Coefficient positivity, reciprocal derivatives,
weighted-stress identities, and both bounded suprema are proved internally.
Only physical circle-jet data remain as transparent PDE inputs. -/
theorem actual_normalized_configuration_error_from_circle_jets {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ η A₀ A₁:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ) (hη:0<η)
    (hA₀:0≤A₀) (hA₁:0≤A₁)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,
    (∀ξ∈K,∀ᶠ y in 𝓝 ξ,‖z y-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) y‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) y (z y)=0) →
    ∀U V:(Fin N→E)→E→ℝ,
    (∀ξ∈K,∀i:Fin N,∀θ:ℝ,ContDiffAt ℝ 1
      (fun w:(Fin N→E)×ℝ=>actualForceCircleJet (fun y:Fin N→E=>y i) (3*ρ) U V w.1 w.2)
      (ξ,θ)) →
    (∀ξ∈K,∀i:Fin N,∀θ:ℝ,
      let F:=fun w:(Fin N→E)×ℝ=>actualForceCircleJet (fun y:Fin N→E=>y i) (3*ρ) U V w.1 w.2
      let L:=fun w:(Fin N→E)×ℝ=>weightedForceCircleJet hΩ hb hg ρ
        (fun y j=>exactOuterAlpha p κ (z y j).1 (z y j).2 hp hq)
        (fun y j=>exactOuterBeta p κ (z y j).1 (z y j).2 hp hq) i w.1 w.2
      let ε:=Real.exp (-(p*concentrationRate κ))
      ‖p • F (ξ,θ)-L (ξ,θ)‖≤A₀*(ε^(m-2)+p*ε^η) ∧
      ‖p • movingParameterDerivative F (ξ,θ)-movingParameterDerivative L (ξ,θ)‖≤
        A₁*(ε^(m-2)+p^2*ε^η)) →
    let Fn:=actualNormalizedForceConfiguration hΩ hb hg p κ ρ hp hq z U V
    let G:=actualWeightedReducedConfiguration hΩ hb hg p κ hp hq z
    let Err:=fun ξ i=>Fn ξ i-G ξ i
    let ε:=Real.exp (-(p*concentrationRate κ))
    (∀ξ∈K,ContDiffAt ℝ 1 Fn ξ ∧ ContDiffAt ℝ 1 G ξ ∧ ContDiffAt ℝ 1 Err ξ) ∧
    (∀ξ∈K,∀i:Fin N,‖Err ξ i‖≤C*(ε^(m-2)+p*ε^η) ∧
      ‖fderiv ℝ (fun y=>Err y i) ξ‖≤C*(ε^(m-2)+p^2*ε^η)) ∧
    (∀ξ∈K,‖Err ξ‖+‖fderiv ℝ Err ξ‖≤C*(ε^(m-2)+p^2*ε^η)) ∧
    sSup (insert 0 ((fun ξ=>‖Err ξ‖) '' K))≤C*(ε^(m-2)+p*ε^η) ∧
    configurationC1Error K Err 0≤C*(ε^(m-2)+p^2*ε^η) := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨Pf,B,hPf,hB,hcompare⟩:=uniform_actual_weighted_force_C0_C1_comparison
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep
  obtain ⟨Pn,Cn,_hPn,hCn,hnormal⟩:=uniform_actual_exact_normalization hΩ hb hg hJ hk₀ hk hK hsub
  obtain ⟨Ps,_Bs,_bs,_hPs,_hBs,_hbs,hstress⟩:=uniform_actual_weighted_green_stress_C1
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hK hsub hρ hinside hsep
  obtain ⟨Pr,_Cr,_hPr,_hCr,hrate⟩:=refined_two_scale_rates hk₀ hk hm hη hA₀ hA₁
  let kv:=12*Real.pi*(3*ρ)*(B+2)*A₀+2*Real.pi*(3*ρ)
  let kd:=24*Real.pi*(3*ρ)*(B+2)*(A₀+A₁)+2*Real.pi*(3*ρ)
  have hkv:0<kv:=by dsimp [kv]; positivity
  have hkd:0<kd:=by dsimp [kd]; positivity
  let c:=Cn*(kv+kd)
  have hc:0<c:=mul_pos hCn (add_pos hkv hkd)
  refine ⟨max Pf (max Pn (max Ps Pr)),2*c+1,
    hPf.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z hnear U V hjoint herr Fn G Err ε
  have hpF:Pf≤p:=(le_max_left _ _).trans hpP
  have hpN:Pn≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpS:Ps≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpR:Pr≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  let r₀:=ε^(m-2)+p*ε^η
  let r₁:=ε^(m-2)+p^2*ε^η
  have hr:=hrate p κ hpR hκ
  have hr₀:0≤r₀:=hr.1
  have hr01:r₀≤r₁:=hr.2.1
  have hr₁:0≤r₁:=hr₀.trans hr01
  have he₀:ε^(m-2)≤r₀:=le_add_of_nonneg_right
    (mul_nonneg (zero_lt_one.trans hp).le (Real.rpow_nonneg (Real.exp_pos _).le _))
  have he₁:ε^(m-2)≤r₁:=he₀.trans hr01
  have hpoint (ξ) (hξ:ξ∈K) (i:Fin N) :
      ContDiffAt ℝ 1 (fun y=>Fn y i) ξ ∧ ContDiffAt ℝ 1 (fun y=>G y i) ξ ∧
      ContDiffAt ℝ 1 (fun y=>Err y i) ξ ∧
      ‖Err ξ i‖≤c*r₀ ∧ ‖fderiv ℝ (fun y=>Err y i) ξ‖≤c*r₁ := by
    let Q:=fun y=>nonlinearForce p (κ*p) (U y) (V y) (y i) (3*ρ)
    let S:=fun y=>circleStressFlux (y i) (3*ρ)
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg y
        (fun j=>exactOuterAlpha p κ (z y j).1 (z y j).2 hp hq)))
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg y
        (fun j=>exactOuterBeta p κ (z y j).1 (z y j).2 hp hq)))
    let b:=fun y=>(exactOuterAlpha p κ (z y i).1 (z y i).2 hp hq *
      exactOuterBeta p κ (z y i).1 (z y i).2 hp hq)⁻¹
    have hh:=hcompare p κ hpF hκ hp hq z ξ hξ (hnear ξ hξ) U V i
      (A₀*r₀) (A₁*r₁) (mul_nonneg hA₀ hr₀) (mul_nonneg hA₁ hr₁)
      hr.2.2.2.1 hr.2.2.2.2 (hjoint ξ hξ i) (herr ξ hξ i)
    have hn:=hnormal p κ hpN hκ hp hq z ξ hξ (hnear ξ hξ) i
    have hs:=hstress p κ hpS hκ hp hq z ξ hξ (hnear ξ hξ) i
    have hev:‖p^2 • Q ξ-S ξ‖≤kv*r₀:=by
      calc
        _ ≤ 12*Real.pi*(3*ρ)*(B+2)*(A₀*r₀)+2*Real.pi*(3*ρ)*ε^(m-2):=hh.2.2.1
        _ ≤ 12*Real.pi*(3*ρ)*(B+2)*(A₀*r₀)+2*Real.pi*(3*ρ)*r₀:=by gcongr
        _ = kv*r₀:=by dsimp [kv]; ring
    have hed:‖fderiv ℝ (fun y=>p^2 • Q y) ξ-fderiv ℝ S ξ‖≤kd*r₁:=by
      have hQd:fderiv ℝ (fun y=>p^2 • Q y) ξ=p^2 • fderiv ℝ Q ξ:=
        ((hh.1.differentiableAt (by norm_num)).hasFDerivAt.const_smul (p^2)).fderiv
      rw [hQd]
      calc
        _ ≤ 24*Real.pi*(3*ρ)*(B+2)*(A₀*r₀+A₁*r₁)+2*Real.pi*(3*ρ)*ε^(m-2):=hh.2.2.2
        _ ≤ 24*Real.pi*(3*ρ)*(B+2)*(A₀*r₁+A₁*r₁)+2*Real.pi*(3*ρ)*r₁:=by gcongr
        _ = kd*r₁:=by dsimp [kd]; ring
    have hnerr:=normalized_target_error_of_germ
      (f:=fun y=>p^2 • Q y) (g:=S) (G:=fun y=>G y i) (b:=b)
      (hh.1.const_smul (p^2)) hh.2.1 hn.2.1 hs.2.2.2.2.2.1
      hCn.le hn.2.2.2.1 hn.2.2.2.2 hev hed
    refine ⟨hnerr.1,hnerr.2.1,hnerr.2.2.1,?_,?_⟩
    · calc
        _ ≤ Cn*(kv*r₀):=hnerr.2.2.2.1
        _ ≤ Cn*((kv+kd)*r₀):=by gcongr; exact le_add_of_nonneg_right hkd.le
        _ = c*r₀:=by dsimp [c]; ring
    · calc
        _ ≤ Cn*(kv*r₀+kd*r₁):=hnerr.2.2.2.2
        _ ≤ Cn*(kv*r₁+kd*r₁):=by gcongr
        _ = c*r₁:=by dsimp [c]; ring
  have hnative (ξ) (hξ:ξ∈K) : ‖Err ξ‖≤c*r₀ ∧ ‖fderiv ℝ Err ξ‖≤c*r₁ := by
    have hh:=configuration_first_jet_bound (F:=Err) (G:=0) (mul_nonneg hc.le hr₀) (mul_nonneg hc.le hr₁)
      (fun i=>(hpoint ξ hξ i).2.2.1.differentiableAt (by norm_num))
      (fun _=>differentiableAt_const 0)
      (fun i=>by simpa only [Pi.zero_apply,sub_zero] using (hpoint ξ hξ i).2.2.2.1)
      (fun i=>by simpa only [Pi.zero_apply,fderiv_const_apply,sub_zero] using (hpoint ξ hξ i).2.2.2.2)
    simpa only [sub_zero,fderiv_zero,Pi.zero_apply] using hh.2.2
  have hcC:c≤2*c+1:=by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro ξ hξ
    exact ⟨contDiffAt_pi.mpr (fun i=>(hpoint ξ hξ i).1),
      contDiffAt_pi.mpr (fun i=>(hpoint ξ hξ i).2.1),
      contDiffAt_pi.mpr (fun i=>(hpoint ξ hξ i).2.2.1)⟩
  · intro ξ hξ i
    exact ⟨(hpoint ξ hξ i).2.2.2.1.trans (mul_le_mul_of_nonneg_right hcC hr₀),
      (hpoint ξ hξ i).2.2.2.2.trans (mul_le_mul_of_nonneg_right hcC hr₁)⟩
  · intro ξ hξ
    calc
      _ ≤ c*r₀+c*r₁:=add_le_add (hnative ξ hξ).1 (hnative ξ hξ).2
      _ ≤ (2*c+1)*r₁:=by nlinarith [mul_le_mul_of_nonneg_left hr01 hc.le]
  · apply csSup_le ⟨0,mem_insert 0 _⟩
    intro r hr
    rcases hr with rfl | ⟨ξ,hξ,rfl⟩
    · positivity
    · exact (hnative ξ hξ).1.trans (mul_le_mul_of_nonneg_right hcC hr₀)
  · have hh:=configurationC1Error_bound (F:=Err) (G:=0)
      (mul_nonneg hc.le hr₀) (mul_nonneg hc.le hr₁)
      (fun ξ hξ=>by simpa only [Pi.zero_apply,sub_zero] using (hnative ξ hξ).1)
      (fun ξ hξ=>by simpa only [fderiv_zero,Pi.zero_apply,sub_zero] using (hnative ξ hξ).2)
    exact hh.2.2.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hr01 hc.le])

end PlanarArxiv.Construction
