import PaperMorseSelectedPhysicalShift
import PaperMorseBoundedWitness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

theorem bounded_modes_give_negative_hessian_space {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁) (hd:∀p hp,(F.B p hp).d=(F.A p hp).d)
    (hc:∀p hp κ,((F.A p hp).a (κ,F.Ξ p hp κ)).c=0)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hL:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1):
    ∃Q:ℝ,∀(p:ℕ→ℝ)(hp:∀n,F.P≤p n)(hp₂:∀n,2≤p n), (∀n,Q≤p n)→Tendsto p atTop atTop→
    ∀(m:ℕ)(u:Fin m→ℕ→Energy D.isOpen)(mu:Fin m→ℕ→ℝ)(R:ℝ), (∀j n,1 < mu j n)→(∀j n,mu j n≤R)→
    (∀j n,weightU D (F.scalarSolution (p n) (hp n) κ hκ) (hp₂ n) (u j n)=mu j n • u j n)→
    (∀j n,u j n≠0)→(∀n i j,i≠j→inner ℝ (u i n) (u j n)=0)→
    m∈PaperRelativeIndex.negativeDimensions (fun x=>MorseDirections.corePair (coordinateHessian L.toContinuousLinearMap x) x):=by
  classical
  obtain ⟨_,hρ,hH,hCg,hM,_,_⟩:=F.constants
  obtain ⟨hm,hσ,_,hη,_,_⟩:=F.parameters
  obtain ⟨G,P,hB⟩:=F.tangent_family hholder hα hα₁ hk₀ hk
  obtain ⟨Q,C,hC,hT⟩:=F.scalar_tangent_profile hholder hα hα₁ hk₀ hk hd
  refine ⟨max P Q,?_⟩
  intro p hp hp₂ hpQ hpt m u mu R hmu hR he hu hort
  let Z:=fun n=>F.scalarSolution (p n) (hp n) κ hκ
  obtain ⟨e,_,_,_,hec,_,_,hw,_,heb,_,ψ,hψ,_,_,_,v,hv,horth,_,hel,_⟩:=
    actual_bounded_parameter_common_witnesses D _ hg hholder hα hα₁ F.interval hk₀ hk hσ hm hρ hH hCg.le
      hη hM (isCompact_closedBall a F.R) F.inside
      (fun x hx i j hij=>(F.separate x hx i j hij).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith)))
      F.B F.Ξ F.inner_limit p hp hp₂ hpt κ hκ Z (fun n=>(F.scalar_fields (p n) (hp n) κ hκ).2)
      u mu hmu he hu hort R hR F.separate
  let ell:=fun n i=>(((F.B (p (ψ n)) (hp (ψ n))).d (κ,F.Ξ (p (ψ n)) (hp (ψ n)) κ)).z i).1
  obtain ⟨φ,hφ,d,hdpos,hdt⟩:=MorseDirections.common_relative_cell_scales (fun n=>p (ψ n)*concentrationRate κ)
    ell (fun n i=>(((F.B (p (ψ n)) (hp (ψ n))).d (κ,F.Ξ (p (ψ n)) (hp (ψ n)) κ)).hz i).1)
  let J:=ψ ∘ φ
  have hJ:=hψ.comp hφ
  let B:=fun n=>Classical.choice (hB (p (J n)) (hp (J n)) ((le_max_left P Q).trans (hpQ (J n))))
  have hpJ:Tendsto (fun n=>p (J n)) atTop atTop:=hpt.comp hJ.tendsto_atTop
  have hT':=hT (fun n=>p (J n)) (fun n=>hp (J n)) (fun n=>(le_max_right P Q).trans (hpQ (J n))) hpJ G B κ hκ
  have hv':∀j,coreCoordinates (v j)≠0:=by
    intro j
    apply coreCoordinates_ne_zero
    obtain ⟨i,hi⟩:=hv j
    exact fun hh=>hi (congrFun hh i)
  have hel' (j:Fin m) (i:Fin N) (R:ℝ):
      TendstoUniformlyOn (fun n y=>e j (J n) ((F.Ξ (p (J n)) (hp (J n)) κ).val i+
        F.radius (p (J n)) (hp (J n)) κ i • y)) (translationMode (v j i)) atTop (closedBall 0 R):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hel j i R) ε hε)
  have hshift (j:Fin m):=F.physical_shift_of_tangents hholder hα hα₁ hk₀ hk hd hc L hL
    (fun n=>p (J n)) (fun n=>hp (J n)) (fun n=>hp₂ (J n)) hpJ G B κ hκ d hdpos hdt
    (fun n=>e j (J n)) (v j) (hv' j) (fun n=>(mu j (J n))⁻¹)
    (fun n=>inv_le_one_of_one_le₀ (hmu j (J n)).le) (fun n=>hw j (J n))
    (fun n=>(hec j (J n)).continuousOn) (fun n=>heb j (J n)) (hel' j)
    hC.le (fun i=>(hT' i).1) (fun i=>(hT' i).2)
  choose s hs hrow using hshift
  simpa only [Fintype.card_fin] using MorseDirections.native_translation_count
    (coordinateHessian L.toContinuousLinearMap) (fun i:Fin N×Fin 2=>d i.1) (fun i=>hdpos i.1)
    (fun j=>coreCoordinates (v j)) s translationPairingConstant_pos hv' hs
    (fun i j hij=>corePair_zero_of_translationCoreGram_zero (horth i j hij)) hrow

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
