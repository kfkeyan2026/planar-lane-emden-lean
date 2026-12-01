import PaperAnnulusLocalIdentification
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Multicore
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction AnnularGreen RadialPower RadialPower.Matching
local notation "E" => PlanarPDE.Plane

/-- A genuine family on one fixed compact convex configuration ball.
The central configuration need not be critical or nondegenerate. -/
structure OrderedNeighborhoodFamily {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (k₀ k₁:ℝ)(a:Fin N→E) where
  R : ℝ
  s : ℝ
  ρ : ℝ
  H : ℝ
  Cg : ℝ
  m : ℝ
  l : ℝ
  u : ℝ
  σ : ℝ
  η : ℝ
  Ccorr : ℝ
  Cforce : ℝ
  P : ℝ
  χ : ℝ→ℝ
  R_pos : 0<R
  s_pos : 0<s
  ρ_pos : 0<ρ
  P_pos : 0<P
  Ccorr_pos : 0<Ccorr
  Cforce_pos : 0<Cforce
  H_nonneg : 0≤H
  Cg_nonneg : 0≤Cg
  interval : ExpansionParameterInterval k₀ k₁ m l u
  hm : 2+σ < m
  hσ : 0<σ
  hσ2 : σ≤2
  hη : 0<η
  hη1 : η<1
  hηm : η ≤ m-2-σ
  admissible : closedBall a R⊆admissibleConfigurations N D.region
  inside : ∀ξ∈closedBall a R,∀i,ball (ξ i) (4*ρ)⊆D.region
  separated : ∀ξ∈closedBall a R,∀i j,i≠j→
    Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))
  s_le_R : s≤R/4
  s_le_ρ : 2*s≤ρ/2
  χsmooth : ContDiff ℝ ∞ χ
  χnear : ∀ᶠt in 𝓝 (0:ℝ),χ t=1
  χrange : ∀t,χ t∈Icc (0:ℝ) 1
  χone : ∀t,0≤t→t≤ρ→χ t=1
  χzero : ∀t,2*ρ≤t→χ t=0
  A : (p:ℝ)→P≤p→ActualC1ReducedFamily D.isOpen
    (D.compact.isBounded.subset subset_closure) hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ (closedBall a R)

theorem OrderedNeighborhoodFamily.small_ball_subset_interior {N:ℕ}{D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}{k₀ k₁:ℝ}{a:Fin N→E}
    (F:OrderedNeighborhoodFamily D hg k₀ k₁ a):ball a F.s⊆interior (closedBall a F.R):=by
  have hs:F.s≤F.R:=F.s_le_R.trans (by linarith [F.R_pos])
  calc
    ball a F.s=interior (ball a F.s):=isOpen_ball.interior_eq.symm
    _⊆interior (closedBall a F.R):=
      interior_mono ((ball_subset_ball hs).trans ball_subset_closedBall)

theorem OrderedNeighborhoodFamily.center_interior {N:ℕ}{D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}{k₀ k₁:ℝ}{a:Fin N→E}
    (F:OrderedNeighborhoodFamily D hg k₀ k₁ a):a∈interior (closedBall a F.R):=
  F.small_ball_subset_interior (mem_ball_self F.s_pos)

theorem exists_ordered_neighborhood_family {N:ℕ} [NeZero N] (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0}(hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α)(hα1:α<1)(hconn:IsPreconnected D.region)
    {k₀ k₁:ℝ}(hk₀:0<k₀)(hk:k₀≤k₁)(a:Fin N→E)
    (ha:a∈admissibleConfigurations N D.region):
    Nonempty (OrderedNeighborhoodFamily D hg k₀ k₁ a):=by
  classical
  obtain ⟨F,hχ⟩:=equivariant_family_exists_with_cutoff D hg hholder hα hα1 hconn hk₀ hk
    (isCompact_singleton (x:=a)) (show ({a}:Set (Fin N→E))⊆admissibleConfigurations N D.region by
      simpa only [singleton_subset_iff] using ha)
  have hai:a∈interior F.neighborhood:=F.inside (mem_singleton a)
  obtain ⟨R,hR,hball⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hai)
  let s:=min (R/4) (F.ρ/4)
  have hs:0<s:=lt_min (by positivity) (by positivity [F.constants.1])
  have hG:∀x∈F.neighborhood,ContDiffAt ℝ 1
      (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg) x:=
    fun x hx=>canonical_configuration_gradient_contDiffAt D.isOpen
      (D.compact.isBounded.subset subset_closure) hg hholder hα hα1 (F.admissible (a:=x) hx)
  refine ⟨{
    R:=R,s:=s,ρ:=F.ρ,H:=F.H,Cg:=F.Cg,m:=F.m,l:=F.l,u:=F.u,σ:=F.σ,η:=F.η,
    Ccorr:=F.Ccorr,Cforce:=F.C,P:=F.P,χ:=F.χ,
    R_pos:=hR,s_pos:=hs,ρ_pos:=F.constants.1,P_pos:=F.constants.2.2.2.1,
    Ccorr_pos:=F.constants.2.2.2.2.1,Cforce_pos:=F.constants.2.2.2.2.2,
    H_nonneg:=F.constants.2.1,Cg_nonneg:=F.constants.2.2.1.le,
    interval:=F.interval,hm:=F.parameters.1,hσ:=F.parameters.2.1,hσ2:=F.parameters.2.2.1,
    hη:=F.parameters.2.2.2.1,hη1:=F.parameters.2.2.2.2.1,hηm:=F.parameters.2.2.2.2.2,
    admissible:=hball.trans F.admissible,
    inside:=fun x hx=>F.balls x (hball hx),separated:=fun x hx=>F.separated x (hball hx),
    s_le_R:=min_le_left _ _,s_le_ρ:=?_,
    χsmooth:=hχ,χnear:=F.cutoffNear,χrange:=F.cutoffRange,χone:=F.cutoffOne,χzero:=F.cutoffZero,
    A:=fun p hp=>(F.A p hp).restrictTo hball F.compact hG }⟩
  have hh:s≤F.ρ/4:=min_le_right _ _
  linarith

end PlanarArxiv.Multicore
