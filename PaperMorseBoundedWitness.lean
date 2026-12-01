import PaperMorseOneParameterWitness
import PaperMorseBoundedParameter
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction BoundaryGeometry.HolderGeometry
open RadialPower
open RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectedLinear
open RadialPower.LinearBarrier RadialPower.ProjectionCell RadialPower.Geometric
local notation "E" => PlanarPDE.Plane

/-- All common physical witnesses for any bounded unstable spectral branch,
with convergence to the threshold derived from the actual equations. -/
theorem actual_bounded_parameter_common_witnesses (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N dM:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region) ∧
      EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (s:Fin dM→ℕ→Energy D.isOpen) (mu:Fin dM→ℕ→ℝ)
    (hmu:∀j n,1 < mu j n)
    (he:∀j n,weightU D (Z n) (hp2 n) (s j n)=mu j n • s j n)
    (hs:∀j n,s j n≠0)
    (hst:∀n i j,i≠j→inner ℝ (s i n) (s j n)=0)
    (R:ℝ) (hbound:∀j n,mu j n≤R)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let ξ:=fun n=>(Ξ (p n) (hp n) κ:Fin N→E)
    let δ:=fun n i=>Real.exp (-(p n*concentrationRate κ+
      (((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1))
    ∃v:Fin dM→ℕ→E→ℝ,∃B:Fin dM→ℕ→ℝ,
      (∀j n,0<B j n) ∧
      (∀jM n,v jM n=ᵐ[volume.restrict D.region](fun x=>(B jM n)⁻¹*j (s jM n) x)) ∧
      (∀j n,ContDiffOn ℝ 1 (v j n) (closure D.region)) ∧
      (∀j n,ContDiffOn ℝ 2 (v j n) D.region) ∧
      (∀j n,EqOn (v j n) 0 (frontier D.region)) ∧
      (∀j n,ProjectionWeak.IsH01Poisson D.region
        (fun x=>(mu j n)⁻¹*(p n*((Z n).u x)^(p n-1)*v j n x)) (v j n)) ∧
      (∀j n x,x∈D.region→-Laplacian.laplacian (v j n) x=
        (mu j n)⁻¹*(p n*((Z n).u x)^(p n-1)*v j n x)) ∧
      (∀j n,∀x∈closure D.region,|v j n x|≤1) ∧
      (∀j n,∃x∈D.region,|v j n x|=1) ∧
      ∃ψ:ℕ→ℕ,StrictMono ψ ∧∃a0∈K,
        (∀i,Tendsto (fun n=>ξ (ψ n) i) atTop (𝓝 (a0 i))) ∧
        ∃c:Fin dM→Fin N→E,
          (∀j,∃i,c j i≠0) ∧
          (∀i j,i≠j→translationCoreGram (c i) (c j)=0) ∧
          (∀j,Tendsto (fun n=>(mu j (ψ n))⁻¹) atTop (𝓝 1)) ∧
          (∀j i R,TendstoUniformlyOn
            (fun n y=>v j (ψ n) (ξ (ψ n) i+δ (ψ n) i • y))
            (bubbleTranslation (c j i)) atTop (closedBall 0 R)) ∧
          ∀j i,Tendsto (fun n=>p (ψ n)*
            ∫x in ball (ξ (ψ n) i) (3*ρ),
              (p (ψ n)*((Z (ψ n)).u x)^(p (ψ n)-1))*v j (ψ n) x)
            atTop (𝓝 0) := by
  have hmut:∀j,Tendsto (fun n=>(mu j n)⁻¹) atTop (𝓝 1):=by
    intro j
    exact actual_bounded_spectral_parameter_tendsto_one D hb hg hholder hα hα1 hJ hk₀ hk hσ hm
      hρ hH hCg hη hM hK hinside A Ξ hin p hp hp2 hpt κ hκ Z hZ
      (s j) (mu j) (hmu j) (he j) (hs j) R (hbound j)
  exact actual_one_parameter_common_witnesses D hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hη hM hK hinside hdisj A Ξ hin p hp hp2 hpt κ hκ Z hZ
    s mu hmu he hs hst hmut hsep

end PlanarArxiv.GroundStateEnergy
