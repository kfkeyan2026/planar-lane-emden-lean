import PaperAnnulusAmbientSymmetry
import PaperKernelOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology ContDiff NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.ProjectedLinear RadialPower.ReducedEquations
open RadialPower.Nondegenerate RadialPower.ConstructedNondegenerate
local notation "E" => PlanarPDE.Plane
local instance compactClosure (D:Domain):CompactSpace (closure D.region):=isCompact_iff_compactSpace.mp D.compact

/-- The same family realizes finite-exponent equivariance, the physical
Dirichlet kernel, and positive physical solutions at its reduced zeros. -/
structure EquivariantFamily {N:ℕ} (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (k₀ k₁:ℝ) (K:Set (Fin N→E)) where
  neighborhood:Set (Fin N→E)
  compact:IsCompact neighborhood
  inside:K⊆interior neighborhood
  admissible:neighborhood⊆admissibleConfigurations N D.region
  ρ : ℝ
  H : ℝ
  Cg : ℝ
  P : ℝ
  Ccorr : ℝ
  C : ℝ
  m : ℝ
  l : ℝ
  u : ℝ
  σ : ℝ
  η : ℝ
  χ:ℝ→ℝ
  interval:ExpansionParameterInterval k₀ k₁ m l u
  parameters:2+σ < m ∧ 0<σ ∧ σ≤2 ∧ 0<η ∧ η<1 ∧ η ≤ m-2-σ
  constants:0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C
  cutoffC2:ContDiff ℝ 2 χ
  cutoffRange:∀s,χ s∈Icc (0:ℝ) 1
  cutoffOne:∀s,0 ≤ s→s≤ρ→χ s=1
  cutoffZero:∀s,2*ρ ≤ s→χ s=0
  cutoffNear:∀ᶠs in 𝓝 (0:ℝ),χ s=1
  balls:∀ξ∈neighborhood,∀i,ball (ξ i) (4*ρ)⊆D.region
  separated:∀ξ∈neighborhood,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))
  green:(closure D.region→ᵇℝ)→L[ℝ](closure D.region→ᵇℝ)
  A:(p:ℝ)→P≤p→ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure) hg
    k₀ k₁ ρ H Cg m η Ccorr C p χ neighborhood
  B:(p:ℝ)→(hp:P≤p)→NondegenerateActualFamily (A p hp) green cutoffC2
  kernel:∀p hp κ (ξ:neighborhood),ξ.val∈K→ActualFullKernelAt (A p hp) green (B p hp) κ ξ
  equivariant:∀p hp (κ:Icc k₀ k₁) (ξ ζ:neighborhood) (e:E≃ₗᵢ[ℝ]E) (τ:Equiv.Perm (Fin N)),
    (∀x,x∈D.region↔e x∈D.region)→(∀i,ζ.val i=e (ξ.val (τ i)))→
    EqOn (((A p hp).uf κ ζ)∘e) ((A p hp).uf κ ξ) (closure D.region) ∧
    EqOn (((A p hp).vf κ ζ)∘e) ((A p hp).vf κ ξ) (closure D.region) ∧
    ∀i,(A p hp).ambientForce κ ζ i=e ((A p hp).ambientForce κ ξ (τ i))
  physical:∀p hp (κ:Icc k₀ k₁) (ξ:neighborhood),(A p hp).ambientForce κ ξ=0 →
    (A p hp).c (κ,ξ)=0 ∧ ∃Z:Solution D p ((κ:ℝ)*p),
      Z.u=(fun x=>((A p hp).d (κ,ξ)).sumU x+((A p hp).a (κ,ξ)).φ x) ∧
      Z.v=(fun x=>((A p hp).d (κ,ξ)).sumV x+((A p hp).a (κ,ξ)).ψ x)

theorem equivariant_family_exists_with_cutoff {N:ℕ} [NeZero N] (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N D.region):
    ∃F:EquivariantFamily D hg k₀ k₁ K,ContDiff ℝ ∞ F.χ:=by
  classical
  let hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ₂,hη,hη₁,hηm⟩:=construction_parameter_selection hk₀ hk
  obtain ⟨L,hL,hKL,hLa,ρ,H,Cg,P,Ccorr,C,χ,hρ,hH,hCg,hP,hCc,hC,hballs,hsep,_hχsmooth,hχ01,hnear,hone,hcut,
    hχ,G,_hGc,_hG,hfamily⟩:=original_full_kernel_family_with_parameters D.isOpen hb hg hholder hα hα1 hconn
      hJ hk₀ hk hm hσ hσ₂ hη hη₁ hηm hK hsub
  choose A B hkernel using hfamily
  have hχb (s:ℝ):|χ s|≤1:=by rw [abs_of_nonneg (hχ01 s).1];exact (hχ01 s).2
  obtain ⟨PE,hPE,hE⟩:=actual_ambient_equivariance (Ccorr:=Ccorr) (C:=C) D hg hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg.le hL hLa hballs hsep hσ hσ₂ hη hη₁ hηm hχb hχ hnear (fun s hs=>hcut s (by linarith))
  obtain ⟨PR,hPR,hReverse⟩:=actual_multiplier_force_domination (m:=m) (C:=C) D.isOpen hb hg hk₀ hk hρ hH
    hCg.le hm0 hη hCc.le hballs hsep (hχ.of_le (by norm_num)) hnear hχ01 hcut
  obtain ⟨PP,hPP,hPos⟩:=chosen_C1_family_zero_multiplier_positive (m:=m) (C:=C) (hg:=hg)
    hconn hk₀ hk hρ hH hCg.le hm0 hη hCc hballs (hχ.of_le (by norm_num)) hnear
  let T:=P+PE+PR+PP
  have hT:0<T:=by dsimp [T];positivity
  have big (p:ℝ) (hp:T≤p):P≤p ∧ PE≤p ∧ PR≤p ∧ PP≤p:=by dsimp [T] at hp;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨{
    neighborhood:=L,compact:=hL,inside:=hKL,admissible:=hLa,
    ρ:=ρ,H:=H,Cg:=Cg,P:=T,Ccorr:=Ccorr,C:=C,m:=m,l:=l,u:=u,σ:=σ,η:=η,χ:=χ,
    interval:=hJ,parameters:=⟨hm,hσ,hσ₂,hη,hη₁,hηm⟩,constants:=⟨hρ,hH,hCg,hT,hCc,hC⟩,
    cutoffC2:=hχ,cutoffRange:=hχ01,cutoffOne:=hone,cutoffZero:=hcut,cutoffNear:=hnear,
    balls:=hballs,separated:=hsep,green:=G,
    A:=fun p hp=>A p (big p hp).1,B:=fun p hp=>B p (big p hp).1,kernel:=fun p hp=>hkernel p (big p hp).1,
    equivariant:=fun p hp=>hE p (big p hp).2.1 (A p (big p hp).1),physical:=?_},_hχsmooth⟩
  intro p hp κ ξ hzero
  let a:=A p (big p hp).1
  obtain ⟨d,_hd,hd⟩:=hReverse p (big p hp).2.2.1 κ
  have hbound:=hd a ξ
  change a.ambientForce κ ξ=0 at hzero
  rw [hzero,norm_zero,mul_zero] at hbound
  have hc:a.c (κ,ξ)=0:=norm_le_zero_iff.mp hbound
  have hc':(a.a (κ,ξ)).c=0:=((a.ha (κ,ξ)).2.2).trans hc
  obtain ⟨hU,hV,hpos,_,hU₀,hV₀,_,_,hPDE⟩:=hPos p (big p hp).2.2.2 a (κ,ξ) (fun j=>congrFun hc' j)
  refine ⟨hc,⟨_,_,(a.a (κ,ξ)).correctedU_C1.continuousOn,(a.a (κ,ξ)).correctedV_C1.continuousOn,
    fun x hx=>(hU x hx).contDiffAt (D.isOpen.mem_nhds hx),fun x hx=>(hV x hx).contDiffAt (D.isOpen.mem_nhds hx),
    fun x hx=>(hpos x hx).1,fun x hx=>(hpos x hx).2,fun _ hx=>hU₀ hx,fun _ hx=>hV₀ hx,
    fun x hx=>(hPDE x hx).1,fun x hx=>(hPDE x hx).2⟩,rfl,rfl⟩

theorem equivariant_family_exists {N:ℕ} [NeZero N] (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N D.region):
    Nonempty (EquivariantFamily D hg k₀ k₁ K):=by
  obtain ⟨F,_⟩:=equivariant_family_exists_with_cutoff D hg hholder hα hα1 hconn hk₀ hk hK hsub
  exact ⟨F⟩

end PlanarArxiv.AnnularGreen
