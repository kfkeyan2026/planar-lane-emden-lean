import PaperMorseBoundedModeCount
import PaperMorseAmplitudeUpper
import PaperMorseFiniteModePartition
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

/-- A genuine intermediate uniform upper bound on the scalar index.
The exact Hessian-dependent count is a separate assertion. -/
theorem actual_scalar_index_upper_three_cores (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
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
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hker:∀n,ClassicalNondegenerate D (Z n)) :
    ∀ᶠn in atTop,∃d:ℕ,d≤3*N ∧
      IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D (Z n) (hp2 n) (hp2 n))) d := by
  classical
  obtain ⟨R,hhi⟩:=actual_uniform_large_mode_bound D hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hη hM hK hinside hdisj A Ξ hin p hp hp2 hpt κ hκ Z hZ
  have hlo:=actual_uniform_bounded_mode_count D hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hη hM hK hinside hdisj A Ξ hin p hp hp2 hpt κ hκ Z hZ hsep R
  filter_upwards [hhi,hlo] with n hnhi hnlo
  obtain ⟨d,mu,g,hi,hg',he,_hpos⟩:=scalar_negative_eigenbasis D hg (hp2 n) (Z n) (hker n)
  refine ⟨d,?_,hi⟩
  have hcount:=finite_spectral_partition_card_bound (weightU D (Z n) (hp2 n)) g mu R
    (fun i=>(he i).1) (fun i=>(he i).2)
    (fun i hz=>by have hh:=hg'.norm_eq_one i; rw [hz,norm_zero] at hh; norm_num at hh)
    (fun i j hij=>hg'.2 hij) hnhi hnlo
  omega

end PlanarArxiv.GroundStateEnergy
