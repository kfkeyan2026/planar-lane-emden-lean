import PaperMorseSelectedPhysicalMoments
import PaperMorsePhysicalMultiplierLimit
import PaperMorseConfigurationCoordinates
import PaperMorseScalePairings

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology NNReal ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy RadialPower RadialPower.ReducedEquations
open RadialPower.Matching RadialPower.ProjectedLinear RadialPower.ProjectionCell RadialPower.LinearInverse
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

def translationPairingConstant :ℝ:=
  2/((-2*Real.exp (1/2))*translationGramMass)*
    ((-(canonicalOuterCoefficientU 1*canonicalOuterCoefficientV 1)/canonicalTranslationGram 1)*translationTestCoefficient)

theorem translationPairingConstant_pos :0<translationPairingConstant:=by
  unfold translationPairingConstant
  have hg₁:canonicalTranslationGram 1<0:=(canonicalTranslationGram_integrable_negative zero_lt_one).2
  have hc:=canonical_outer_coefficients_pos (κ:=1) zero_lt_one
  have hA:(-2*Real.exp (1/2))*translationGramMass<0:=mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) translationGramMass_pos
  exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (by norm_num) hA)
    (mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hc.1 hc.2)) hg₁) translationTestCoefficient_neg)

theorem physical_shift_of_tangents {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁) (hd:∀p hp,(F.B p hp).d=(F.A p hp).d)
    (hc:∀p hp κ,((F.A p hp).a (κ,F.Ξ p hp κ)).c=0)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hL:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (p:ℕ→ℝ)(hp:∀n,F.P≤p n)(hp₂:∀n,2≤p n)(hpt:Tendsto p atTop atTop)
    (G:(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ))
    (B:∀n,NondegenerateActualFamily (F.A (p n) (hp n)) G F.cutoff_two)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (d:Fin N→ℝ) (hdpos:∀i,0<d i)
    (hdt:∀i,Tendsto (fun n=>F.radius (p n) (hp n) κ i/Real.exp (-(p n*concentrationRate κ))) atTop (𝓝 (d i)))
    (e:ℕ→E→ℝ) (v:Fin N→E) (hv:coreCoordinates v≠0)
    (lam:ℕ→ℝ) (hl:∀n,lam n≤1)
    (hw:∀n,ProjectionWeak.IsH01Poisson D.region (fun x=>lam n*(p n*((F.scalarSolution (p n) (hp n) κ hκ).u x)^(p n-1)*e n x)) (e n))
    (hec:∀n,ContinuousOn (e n) (closure D.region)) (heb:∀n x,x∈closure D.region→|e n x|≤1)
    (hel:∀j R,TendstoUniformlyOn (fun n y=>e n ((F.Ξ (p n) (hp n) κ).val j+F.radius (p n) (hp n) κ j • y))
      (translationMode (v j)) atTop (closedBall 0 R))
    {C:ℝ} (hC:0≤C)
    (hbT:∀ν:Fin N×Fin 2,∀n x,x∈closure D.region→|p n*F.radius (p n) (hp n) κ ν.1*F.tangentSum (B n) κ ν x|≤C)
    (hTl:∀(ν:Fin N×Fin 2) j R,TendstoUniformlyOn (fun n y=>p n*F.radius (p n) (hp n) κ ν.1*
      F.tangentSum (B n) κ ν ((F.Ξ (p n) (hp n) κ).val j+F.radius (p n) (hp n) κ j • y))
      (fun y=>if j=ν.1 then (-2*Real.exp (1/2))*translationMode (EuclideanSpace.single ν.2 1) y else 0)
      atTop (closedBall 0 R)):
    ∃s<0,∀x:Fin N×Fin 2→ℝ,
      s*MorseDirections.corePair (fun i=>coreCoordinates v i/d i.1) x=translationPairingConstant*
        MorseDirections.corePair (coordinateHessian L.toContinuousLinearMap x)
          (MorseDirections.coreScale (fun i:Fin N×Fin 2=>d i.1) (coreCoordinates v)):=by
  let Z:=fun n=>F.scalarSolution (p n) (hp n) κ hκ
  let ξ:=fun n=>F.Ξ (p n) (hp n) κ
  let t:=fun n (i:Fin N×Fin 2)=>fderiv ℝ ((B n).T κ) (ξ n) (configurationCoordinateDirection i.1 i.2)
  let I:=fun n i=>∫x in D.region,(p n*((Z n).u x)^(p n-1))*e n x*F.tangentSum (B n) κ i x
  let Q:=fun n j=>∫x in D.region,((F.A (p n) (hp n)).d (κ,ξ n)).testingWeight F.χ j x*e n x
  have hi n:(ξ n).val∈interior (closedBall a F.R):=by
    simpa only [interior_closedBall a F.constants.1.ne'] using F.center_in_ball (p n) (hp n) κ
  have hCa:((-2*Real.exp (1/2))*translationGramMass)≠0:=
    mul_ne_zero (by positivity) translationGramMass_pos.ne'
  obtain ⟨s,hs,_,hrow⟩:=MorseDirections.rescale_physical_pairings
    (coordinateHessian L.toContinuousLinearMap) (coordinateHessian_surjective L) (coreCoordinates v)
    (fun i:Fin N×Fin 2=>d i.1) hv (fun i=>hdpos i.1) p (fun n=>Real.exp (-(p n*concentrationRate κ)))
    lam (fun n i=>F.radius (p n) (hp n) κ i.1) (fun _=>Real.exp_pos _) (fun _ _=>Real.exp_pos _)
    (fun i=>hdt i.1) (Eventually.of_forall hl) I Q (fun n i=>(t n i).2) hCa translationPairingConstant_pos
    (fun i=>F.physical_weighted_tangent_limit hholder hα hα₁ hk₀ hk p hp hpt κ hκ e
      (fun n=>F.tangentSum (B n) κ i) i v hec
      (fun n=>((closedDatumExtension (t n i).1.1).continuous.add (closedDatumExtension (t n i).1.2).continuous).continuousOn)
      heb hC (hbT i) hel (hTl i))
    (F.physical_test_limit hd p hp hpt κ hκ e v hec heb hel) (by
      intro i j
      obtain ⟨_,hρ,hH,hCg,hM,_,_⟩:=F.constants
      obtain ⟨hm,hσ,_,hη,_,_⟩:=F.parameters
      have hh:=actual_multiplier_derivative_limit D.isOpen _ hg hholder hα hα₁ F.interval hk₀ hk
        hH hρ hCg.le (by linarith) hη hM.le (isCompact_closedBall a F.R) F.admissible F.cutoff_two F.cutoffNear
        F.cutoffRange F.cutoffZero F.inside F.separate p hpt (fun n=>F.A (p n) (hp n)) (fun _=>G) B κ ξ hi
        (fun n=>hc _ _ _) (F.center_tendsto hp hpt κ) (configurationCoordinateDirection i.1 i.2) j.1 j.2
      simpa only [radius,hd,t,ξ,hκ,hL.fderiv,coordinateHessian_apply,mul_div_assoc,div_mul_eq_mul_div] using hh)
    (fun n i=>actual_center_tangent_pairing_of_weak D _ hg (F.A (p n) (hp n)) (B n) κ hκ (ξ n) (hi n)
      (hc _ _ _) (hp₂ n) (Z n) (F.scalar_fields (p n) (hp n) κ hκ).1 (e n) (lam n) (hec n) (hw n)
      (configurationCoordinateDirection i.1 i.2))
  exact ⟨s,hs,hrow⟩

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
