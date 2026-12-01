import PaperIdentificationPolynomialTube
import PaperIdentificationSolutionClosedPair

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
open RadialPower RadialPower.Matching RadialPower.ProjectedLinear RadialPower.TubeUniqueness
local notation "Plane" => PlanarPDE.Plane

theorem same_family_unique_identification_of_closed_error (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) {N:ℕ}
    {k₀ k₁ m l u σ η ρ H Cg Ccorr Cforce:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    {K Ks K₀:Set (Fin N→Plane)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations N D.region) (hKs:IsCompact Ks) (hKssub:Ks⊆interior K)
    (O:Set (Fin N→Plane)) (hO:IsOpen O) (hOKs:O⊆Ks)
    (hlabel:∀ξ∈O,∀β∈O,∀i,‖β i-ξ i‖≤ρ/2)
    (hK₀:IsCompact K₀) (hK₀O:K₀⊆O)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρ ≤ s → χ s=0)
    (hχone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hCcorr:0<Ccorr)
    {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (κ:ℕ→Icc k₀ k₁)
    (hq:∀n,q n=(κ n:ℝ)*p n)
    (A:∀n,ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρ H Cg m η Ccorr Cforce (p n) χ K)
    (ξ₀:ℕ→K) (hξ₀:∀ᶠn in atTop,(ξ₀ n:Fin N→Plane)∈K₀)
    (Z:∀n,Solution D (p n) (q n))
    (he:∃c>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      |(Z n).u x-((A n).d (κ n,ξ₀ n)).sumU x|+
      |(Z n).v x-((A n).d (κ n,ξ₀ n)).sumV x|≤C*Real.exp (-c*p n)) :
    ∀ᶠn in atTop,∃!ξ:{ξ:K // (ξ:Fin N→Plane)∈O},
      (A n).ambientForce (κ n) ξ.val=0 ∧
      EqOn (Z n).u ((A n).uf (κ n) ξ.val) (closure D.region) ∧
      EqOn (Z n).v ((A n).vf (κ n) ξ.val) (closure D.region) := by
  let hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨P,cstar,hP,hcstar,hTube⟩:=actual_polynomial_tube_unique_representation
    D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hm hρ hH hCg
    hK hConv hsub hKs hKssub hinside hsep hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχone hχcut
    hCcorr O hO hOKs hlabel K₀ hK₀ hK₀O
  let z:=fun n=>solutionClosedPair (Z n)
  let b:=fun n=>(((A n).d (κ n,ξ₀ n)).closedU,((A n).d (κ n,ξ₀ n)).closedV)
  have ht:∀ᶠn in atTop,‖(z n).1-(b n).1‖+‖(z n).2-(b n).2‖≤cstar/(p n)^2:=by
    apply closed_pair_polynomial_tube hpt z b _ hcstar
    obtain ⟨c,hc,C,hC,he⟩:=he
    exact ⟨c,hc,C,hC,he.mono (fun n hn x=>hn x x.property)⟩
  filter_upwards [ht,hξ₀,hpt.eventually_ge_atTop P] with n ht hξ₀ hp
  have hpos:PositiveClassicalPair D.region (p n) ((κ n:ℝ)*p n) (z n):=by
    rw [←hq n]
    exact solutionClosedPair_positive (Z n)
  obtain ⟨β,⟨hf,hz⟩,hunique⟩:=hTube (p n) hp (A n) (κ n) (ξ₀ n) hξ₀ (z n) hpos ht
  have hfields:=(solutionClosedPair_eq_fields_iff (A n) (κ n) β.val (Z n)).mp hz
  refine ⟨β,⟨hf,hfields⟩,?_⟩
  intro γ hγ
  apply hunique γ
  exact ⟨hγ.1,(solutionClosedPair_eq_fields_iff (A n) (κ n) γ.val (Z n)).mpr hγ.2⟩

end PlanarArxiv.Multicore
