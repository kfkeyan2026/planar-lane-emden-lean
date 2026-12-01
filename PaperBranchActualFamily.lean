import PaperMainPropertiesSameConstruction
import PaperGroundStateClassicalKernel
import PaperBranchSelectedPeaks
import PaperTubeFamilyFields

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarArxiv.Construction PlanarArxiv.GroundStateEnergy
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower Matching MatchingGreen ReducedEquations ProjectedLinear LinearInverse NonlinearFixedPoint
open ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => PlanarPDE.Plane

/-- A selected branch of the actual reduction. The fixed cutoff and ball,
the projected fields and the physical Dirichlet solution share one center
map. Uniqueness below is uniqueness of a zero in the open ball. -/
structure SelectedPhysicalBranch (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} (k₀ k₁:ℝ) (a:Fin N→Plane) where
  R : ℝ
  ρ : ℝ
  H : ℝ
  Cg : ℝ
  Ccorr : ℝ
  Cforce : ℝ
  P : ℝ
  m : ℝ
  l : ℝ
  u : ℝ
  σ : ℝ
  η : ℝ
  χ : ℝ→ℝ
  interval : ExpansionParameterInterval k₀ k₁ m l u
  parameters : 2+σ < m ∧ 0<σ ∧ σ≤2 ∧ 0<η ∧ η<1 ∧ η ≤ m-2-σ
  constants : 0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<Ccorr ∧ 0<Cforce ∧ 0<P
  cutoffSmooth : ContDiff ℝ ∞ χ
  cutoffRange : ∀s,χ s∈Icc (0:ℝ) 1
  cutoffOne : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1
  cutoffZero : ∀ s, 2*ρ ≤ s → χ s = 0
  cutoffNear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1
  admissible : closedBall a R⊆admissibleConfigurations N D.region
  inside : ∀x∈closedBall a R,∀i,ball (x i) (4*ρ)⊆D.region
  separate : ∀x∈closedBall a R,∀i j,i≠j→Disjoint (ball (x i) (4*ρ)) (ball (x j) (4*ρ))
  A : (p:ℝ)→P≤p→ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
    hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ (closedBall a R)
  B : (p:ℝ)→P≤p→ActualReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
    hg k₀ k₁ ρ H Cg m η Ccorr Ccorr p χ (closedBall a R)
  Ξ : (p:ℝ)→P≤p→Icc k₀ k₁→closedBall a R
  W : (p:ℝ)→P≤p→(κ:Icc k₀ k₁)→Solution D p ((κ:ℝ)*p)
  center_continuous : ∀p hp,Continuous (Ξ p hp)
  center_limit : ∀ε>0,∃Q:ℝ,P≤Q ∧ ∀p hp,Q≤p→∀κ,‖(Ξ p hp κ:Fin N→Plane)-a‖<ε
  center_in_ball : ∀p hp κ,(Ξ p hp κ:Fin N→Plane)∈ball a R
  center_zero : ∀p hp κ,(A p hp).ambientForce κ (Ξ p hp κ)=0
  unique_zero : ∀p hp κ,(∃!x:ball a R,(A p hp).ambientForce κ x=0)
  physical : ∀p hp κ (x:closure D.region),
    ((A p hp).a (κ,Ξ p hp κ)).correctedClosedPair.1 x=(W p hp κ).u x ∧
    ((A p hp).a (κ,Ξ p hp κ)).correctedClosedPair.2 x=(W p hp κ).v x
  fields : ∀p hp κ,EqOn (W p hp κ).u ((B p hp).correctedU (κ,Ξ p hp κ)) (closure D.region) ∧
    EqOn (W p hp κ).v ((B p hp).correctedV (κ,Ξ p hp κ)) (closure D.region)
  ndeg : ∀p hp κ,ClassicalNondegenerate D (W p hp κ)
  inner_limit : SelectedInnerScale B Ξ
  outer_limit : SelectedOuterLimit B Ξ a
  energy_limit : SelectedEnergyLimit B Ξ a
  local_peaks : SelectedPrescribedLocalPeaks B Ξ a

theorem selected_physical_branch_exists_with_data (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {N:ℕ} [NeZero N] {a:Fin N→Plane} (ha:a∈admissibleConfigurations N D.region)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (hcrit:canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg a=0) :
    ∃F:SelectedPhysicalBranch D hg k₀ k₁ a,
      (∀p hp,(F.B p hp).d=(F.A p hp).d) ∧
      (∀p hp κ,((F.A p hp).a (κ,F.Ξ p hp κ)).c=0) := by
  classical
  let hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨m,l,u,σ,η,hJ,_hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,Cr,B₀,b,T,Ts,hR,hρ,hH,hCg,hP₀,hCc,hCf,_hCr,_hB,_hb,_hT,_hTs,
    hK,_hcv,hsub,hχinf,hχb,hone,hcut,hχ01,hnear,hinside,hsep,A,Bf,_hAB,_hopen,_hconv,_hstar,hA⟩:=
    main_properties_joint_chosen_family D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit
  choose Ξ U V hΞ _hΞv _hUV _hUVc hChosen _hContinuity using hA
  have hcz : ∀p hp κ j,((A p hp).a (κ,Ξ p hp κ)).c j=0:=fun p hp κ=>(hChosen p hp κ).2.2.2.2.2.1
  have hlim : Tendsto (fun p:ℝ=>T*Real.log p/p) atTop (𝓝 0):=by
    have hh:=(Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul T
    simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
  have hconv : ∀ε>0,∃Q:ℝ,P₀≤Q ∧ ∀p hp,Q≤p→∀κ,‖(Ξ p hp κ:Fin N→Plane)-a‖<ε:=by
    intro ε hε
    obtain ⟨Q,hQ⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    exact ⟨max P₀ Q,le_max_left _ _,fun p hp hpQ κ=>((hChosen p hp κ).2.2.2.2.2.2.1).trans_lt
      (hQ _ ((le_max_right _ _).trans hpQ))⟩
  have hχ : ContDiff ℝ 2 χ:=hχinf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  obtain ⟨PN,_hPN,hNondeg⟩:=main_properties_chosen_nondegenerate (C:=Cforce)
    D.isOpen hb hg hholder hα hα1 hconn hJ hk₀ hk hm hρ hH hCg.le hCc hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχ01 hχ hnear hone hcut
  obtain ⟨P,hStart,hP,B,hB,hInner,hOuter,hEnergy,_hLocal,_hFixed,hPeaks⟩:=
    main_properties_shared_construction D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hm hρ hH hCg.le
      hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hone (fun s hs=>hcut s (by linarith))
      hCc (le_max_left P₀ PN) A Ξ (mem_closedBall_self hR.le) hconv hcz
  let A' := fun p (hp:P≤p)=>A p (hP.trans hp)
  let Ξ' := fun p (hp:P≤p)=>Ξ p (hP.trans hp)
  have hw (p:ℝ) (hp:P≤p) (κ:Icc k₀ k₁) :
      ∃W:Solution D p ((κ:ℝ)*p),
      (∀x:closure D.region,((A' p hp).a (κ,Ξ' p hp κ)).correctedClosedPair.1 x=W.u x ∧
        ((A' p hp).a (κ,Ξ' p hp κ)).correctedClosedPair.2 x=W.v x) ∧
      (EqOn W.u ((B p hp).correctedU (κ,Ξ' p hp κ)) (closure D.region) ∧
        EqOn W.v ((B p hp).correctedV (κ,Ξ' p hp κ)) (closure D.region)) ∧ ClassicalNondegenerate D W:=by
    let x:=Ξ' p hp κ
    obtain ⟨hball,_hz,_hun,⟨M,hM⟩,_hraw,hc,_⟩:=hChosen p (hP.trans hp) κ
    have hi:(x:Fin N→Plane)∈interior (closedBall a R):=by simpa only [interior_closedBall a hR.ne'] using hball
    have hinj:Function.Injective (fderiv ℝ ((A' p hp).ambientForce κ) x):=by rw [←hM];exact M.injective
    obtain ⟨hU,hV,hUc,hVc,hUf,hVf,hpos,he,hnd⟩:=hNondeg p ((le_max_right _ _).trans (hStart.trans hp))
      (A' p hp) κ x hi (funext hc) hinj
    let W:Solution D p ((κ:ℝ)*p):={
      u:=_ , v:=_
      continuous_u:=hUc.continuousOn, continuous_v:=hVc.continuousOn
      smooth_u:=fun y hy=>(hU y hy).contDiffAt (D.isOpen.mem_nhds hy)
      smooth_v:=fun y hy=>(hV y hy).contDiffAt (D.isOpen.mem_nhds hy)
      positive_u:=fun y hy=>(hpos y hy).1, positive_v:=fun y hy=>(hpos y hy).2
      boundary_u:=fun _ hy=>hUf hy, boundary_v:=fun _ hy=>hVf hy
      equation_u:=fun y hy=>(he y hy).1, equation_v:=fun y hy=>(he y hy).2 }
    exact ⟨W,fun y=>((A' p hp).a (κ,x)).correctedClosedPair_apply y,
      ⟨fun y _=>((hB p hp).2.2.2.1 _ y).symm,fun y _=>((hB p hp).2.2.2.2 _ y).symm⟩,hnd.classical_kernel⟩
  choose W hphys hfields hnd using hw
  refine ⟨⟨R,ρ,H,Cg,Ccorr,Cforce,P,m,l,u,σ,η,χ,hJ,⟨hm,hσ,hσ2,hη,hη1,hηm⟩,
    ⟨hR,hρ,hH,hCg,hCc,hCf,hP₀.trans_le hP⟩,hχinf,hχ01,hone,hcut,hnear,hsub,hinside,hsep,
    A',B,Ξ',W,fun p hp=>hΞ p (hP.trans hp),?_,fun p hp κ=>(hChosen p (hP.trans hp) κ).1,
    fun p hp κ=>(hChosen p (hP.trans hp) κ).2.1,fun p hp κ=>(hChosen p (hP.trans hp) κ).2.2.1,
    hphys,hfields,hnd,hInner,hOuter,hEnergy,hPeaks⟩,fun p hp=>(hB p hp).1,
    fun p hp κ=>funext (hcz p (hP.trans hp) κ)⟩
  intro ε hε
  obtain ⟨Q,_hQ,hbound⟩:=hconv ε hε
  exact ⟨max P Q,le_max_left _ _,fun p hp hq κ=>hbound p (hP.trans hp) ((le_max_right _ _).trans hq) κ⟩

theorem selected_physical_branch_exists (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {N:ℕ} [NeZero N] {a:Fin N→Plane} (ha:a∈admissibleConfigurations N D.region)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (hcrit:canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg a=0) :
    Nonempty (SelectedPhysicalBranch D hg k₀ k₁ a) := by
  obtain ⟨F,_,_⟩:=selected_physical_branch_exists_with_data D hg hholder hα hα1 hconn hk₀ hk ha L hHess hcrit
  exact ⟨F⟩

end PlanarArxiv.BranchSeparation
