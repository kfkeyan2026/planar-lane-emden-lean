import PaperMorseSelectedTangentFamily
import PaperMorseTangentCoreLimit
import PaperMorseSymmetricReduction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal ContDiff BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.Matching RadialPower.ProjectedLinear RadialPower.ProjectionCell
open Construction GroundStateEnergy RadialPower RadialPower.ReducedEquations
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

def radius (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (i:Fin N):ℝ:=
  Real.exp (-(p*concentrationRate κ+(((F.B p hp).d (κ,F.Ξ p hp κ)).z i).1))

theorem radius_tendsto {p:ℕ→ℝ} (hp:∀n,F.P≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (i:Fin N):
    Tendsto (fun n=>F.radius (p n) (hp n) κ i) atTop (𝓝 0):=
  (F.inner_limit.path_scales hp hpt (fun _=>κ)
    (by simpa only [hκ] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)))
    zero_lt_one i).1

def tangentSum {p:ℝ} {hp:F.P≤p} {G:(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ)}
    (B:NondegenerateActualFamily (F.A p hp) G F.cutoff_two) (κ:Icc k₀ k₁) (ν:Fin N×Fin 2):
    E→ℝ:=
  let t:=fderiv ℝ (B.T κ) (F.Ξ p hp κ) (configurationCoordinateDirection ν.1 ν.2)
  fun x=>closedDatumExtension t.1.1 x+closedDatumExtension t.1.2 x

theorem scalar_tangent_profile {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁) (hd:∀p hp,(F.B p hp).d=(F.A p hp).d):
    ∃Q C:ℝ,0<C ∧ ∀(p:ℕ→ℝ)(hp:∀n,F.P≤p n), (∀n,Q≤p n)→Tendsto p atTop atTop→
    ∀(G:(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ))
    (B:∀n,NondegenerateActualFamily (F.A (p n) (hp n)) G F.cutoff_two)
    (κ:Icc k₀ k₁), (κ:ℝ)=1→∀ν:Fin N×Fin 2,
    let T:=fun n=>F.tangentSum (B n) κ ν
    let δ:=fun n=>F.radius (p n) (hp n) κ
    let ξ:=fun n=>(F.Ξ (p n) (hp n) κ:Fin N→E)
    (∀n x,x∈closure D.region→|p n*δ n ν.1*T n x|≤C) ∧
    ∀j R,TendstoUniformlyOn (fun n y=>p n*δ n ν.1*T n (ξ n j+δ n j • y))
      (fun y=>if j=ν.1 then (-2*Real.exp (1/2))*translationMode (EuclideanSpace.single ν.2 1) y else 0)
      atTop (closedBall 0 R):=by
  obtain ⟨hR,hρ,hH,hCg,hM,_,hP⟩:=F.constants
  obtain ⟨hm,hσ,hσ₂,hη,hη₁,hηm⟩:=F.parameters
  obtain ⟨ζ,hζ,hζb,hone,hcut⟩:=exists_unique_zero_transport_cutoff hρ
  obtain ⟨Q,Ct,Cb,_,_,hCb,hT⟩:=scalar_center_tangent_bounds (C:=F.Cforce)
    D.isOpen _ hg hholder hα hα₁ F.interval hk₀ hk hm hρ hH hCg.le hM
    (isCompact_closedBall a F.R) F.admissible F.inside F.separate hσ hσ₂ hη hη₁ hηm
    F.cutoffRange F.cutoff_two F.cutoffNear F.cutoffOne F.cutoffZero hζ hζb hone hcut
  refine ⟨Q,Cb,hCb,?_⟩
  intro p hp hQ hpt G B κ hκ ν T δ ξ
  let t:=fun n=>(κ,F.Ξ (p n) (hp n) κ)
  let w:=fun n=>(F.B (p n) (hp n)).correctedU (t n)
  let Z:=fun n=>F.scalarSolution (p n) (hp n) κ hκ
  have hp0 n:=hP.trans_le (hp n)
  have hfield n:=F.scalar_fields (p n) (hp n) κ hκ
  have hw n:EqOn (Z n).u (w n) D.region:=(hfield n).2.1.mono subset_closure
  have hreg n x (hx:x∈D.region):DifferentiableAt ℝ (w n) x:=by
    apply ((Z n).smooth_u x hx |>.differentiableAt (by norm_num)).congr_of_eventuallyEq
    filter_upwards [D.isOpen.mem_nhds hx] with y hy using (hw n hy).symm
  have hbound n:
      (∀x∈D.region,|T n x+ζ ‖x-ξ n ν.1‖*(2*coordinatePartial (w n) ν.2 x)|≤Ct/p n) ∧
      (∀x∈closure D.region,|p n*δ n ν.1*T n x|≤Cb):=by
    have hi:(ξ n)∈interior (closedBall a F.R):=by
      simpa only [interior_closedBall a hR.ne'] using F.center_in_ball (p n) (hp n) κ
    have ht:=hT (p n) (hQ n) (F.A (p n) (hp n)) G (B n) κ (F.Ξ (p n) (hp n) κ) hi ν (w n)
      (fun x hx=>((hfield n).1 x hx).1.symm.trans (hw n hx))
      (fun x hx=>(((hfield n).1 x hx).2.symm.trans (equal_exponent_components D (hp0 n) (Z n) (subset_closure hx)).symm).trans (hw n hx))
    simpa only [δ,radius,hd,ActualC1ReducedFamily.hdx,tangentSum,T,ξ] using ht
  refine ⟨fun n=>(hbound n).2,?_⟩
  have hcore:=ordinary_tangent_core_limit hρ hp0 ξ δ (fun _ _=>Real.exp_pos _) (F.radius_tendsto hp hpt κ hκ)
    (fun n=>F.inside _ (F.Ξ (p n) (hp n) κ).property) (fun n=>F.separate _ (F.Ξ (p n) (hp n) κ).property)
    hone hcut ν.1 T (fun n=>coordinatePartial (w n) ν.2)
    (fun y=>Real.exp (1/2)*translationMode (EuclideanSpace.single ν.2 1) y) (fun n=>(hbound n).1)
    (F.inner_limit.scalar_spatial_derivative_limit hp hpt κ hκ ν.1 _ hreg)
  simpa only [←mul_assoc] using hcore

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
