import PaperIdentificationPolynomialTube
import PaperTubeUniquenessActualRigidity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction NNReal ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching RadialPower.ProjectedLinear
local notation "Plane" => PlanarPDE.Plane

theorem same_family_identification_of_closed_error (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) {N:ℕ}
    {k₀ k₁ m l u σ η ρ H Cg Ccorr Cforce:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    {K K₀:Set (Fin N→Plane)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations N D.region) (hK₀:IsCompact K₀) (hK₀sub:K₀⊆interior K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρ ≤ s → χ s=0)
    {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (κ:ℕ→Icc k₀ k₁)
    (hq:∀n,q n=(κ n:ℝ)*p n)
    (A:∀n,ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρ H Cg m η Ccorr Cforce (p n) χ K)
    (ξ₀:ℕ→K) (hξ₀:∀ᶠn in atTop,(ξ₀ n:Fin N→Plane)∈K₀)
    (Z:∀n,Solution D (p n) (q n))
    (he:∃c>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      |(Z n).u x-((A n).d (κ n,ξ₀ n)).sumU x|+
      |(Z n).v x-((A n).d (κ n,ξ₀ n)).sumV x|≤C*Real.exp (-c*p n)) :
    ∃C>0,∀ᶠn in atTop,∃ξ:K,(ξ:Fin N→Plane)∈interior K ∧
      ‖(ξ:Fin N→Plane)-(ξ₀ n:Fin N→Plane)‖≤C/p n ∧
      EqOn (Z n).u ((A n).uf (κ n) ξ) (closure D.region) ∧
      EqOn (Z n).v ((A n).vf (κ n) ξ) (closure D.region) ∧
      ((A n).a (κ n,ξ)).c=0 ∧ (A n).ambientForce (κ n) ξ=0 := by
  let hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨P,cstar,C,hP,hcstar,hC,hTube⟩:=actual_family_polynomial_tube_rigidity
    D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hm hρ hH hCg
    hK hConv hsub hK₀ hK₀sub hinside hsep hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut
  let z:=fun n=>(closedContinuousDatum hb (Z n).u (Z n).continuous_u,
    closedContinuousDatum hb (Z n).v (Z n).continuous_v)
  let b:=fun n=>(((A n).d (κ n,ξ₀ n)).closedU,((A n).d (κ n,ξ₀ n)).closedV)
  have ht:∀ᶠn in atTop,‖(z n).1-(b n).1‖+‖(z n).2-(b n).2‖≤cstar/(p n)^2:=by
    apply closed_pair_polynomial_tube hpt z b _ hcstar
    obtain ⟨c,hc,C,hC,he⟩:=he
    exact ⟨c,hc,C,hC,he.mono (fun n hn x=>hn x x.property)⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,hξ₀,hpt.eventually_ge_atTop P] with n ht hξ₀ hp
  obtain ⟨ξ,hi,hmove,heq,hc,hforce⟩:=hTube (p n) hp (A n) (κ n) (ξ₀ n) hξ₀ (z n)
    (Z n).u (Z n).v (fun _=>⟨rfl,rfl⟩)
    (fun x hx=>((Z n).smooth_u x hx).contDiffWithinAt)
    (fun x hx=>((Z n).smooth_v x hx).contDiffWithinAt)
    (Z n).continuous_u (Z n).continuous_v (Z n).boundary_u (Z n).boundary_v
    (fun x hx=>⟨(Z n).positive_u x hx,(Z n).positive_v x hx⟩)
    (fun x hx=>⟨(Z n).equation_u x hx,by simpa only [←hq n] using (Z n).equation_v x hx⟩) ht
  refine ⟨ξ,hi,hmove,?_,?_,hc,hforce⟩
  · intro x hx
    have hh:=congrArg (fun w:((closure D.region→ᵇℝ)×(closure D.region→ᵇℝ))=>w.1 ⟨x,hx⟩) heq
    change (Z n).u x=((A n).d (κ n,ξ)).sumU x+((A n).a (κ n,ξ)).φ x at hh
    exact hh.trans (((A n).hfields (κ n) ξ).1 hx).symm
  · intro x hx
    have hh:=congrArg (fun w:((closure D.region→ᵇℝ)×(closure D.region→ᵇℝ))=>w.2 ⟨x,hx⟩) heq
    change (Z n).v x=((A n).d (κ n,ξ)).sumV x+((A n).a (κ n,ξ)).ψ x at hh
    exact hh.trans (((A n).hfields (κ n) ξ).2 hx).symm

end PlanarArxiv.Multicore
