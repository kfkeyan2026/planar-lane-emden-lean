import PaperMorsePhysicalTangentTesting
import PaperClassicalH01

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction RadialPower
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.ReducedEquations
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane

/-- The arithmetic mean of the two ordinary tangent components is a
physical scalar energy vector. Its pairing with every H01 test vector
is exactly the ordinary multiplier derivative against that test. -/
theorem actual_mean_tangent_energy (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M C p χ K)
    {G:(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ)} {hχ:ContDiff ℝ 2 χ}
    (B:NondegenerateActualFamily A G hχ) (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1)
    (ξ:K) (hξ:(ξ:Fin N→E)∈interior K) (hc:(A.a (κ,ξ)).c=0)
    (hp:2≤p) (Z:Solution D p p)
    (hZ:∀x∈D.region,Z.u x=(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x ∧
      Z.v x=(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x)
    (v:Fin N→E):
    let t:=fderiv ℝ (B.T κ) ξ v
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    ∃s:Energy D.isOpen,(j s:E→ℝ)=ᵐ[volume.restrict D.region]
      (fun x=>(closedDatumExtension t.1.1 x+closedDatumExtension t.1.2 x)/2) ∧
      ∀k:Energy D.isOpen,inner ℝ (groundStateSchur D Z hp hp s) k=
        ∑i,t.2 i*(∫x in D.region,(A.d (κ,ξ)).testingWeight χ i x*j k x):=by
  intro t j
  let u:=fun x:E=>closedDatumExtension t.1.1 x
  let w:=fun x:E=>closedDatumExtension t.1.2 x
  let a:=fun x=>p*(Z.u x)^(p-1)
  let f:=fun x=>∑i,t.2 i*(A.d (κ,ξ)).testingWeight χ i x
  obtain ⟨_,_,_,_,hU,hV⟩:=B.tangent κ ξ hξ hc v
  have hu:IsH01Poisson D.region (fun x=>a x*w x+f x) u:=by
    apply isH01Poisson_source_congr D.isOpen hU
    intro x hx
    dsimp only [a,w,f,u]
    rw [A.hdp,←(hZ x hx).2,←equal_exponent_components D (by linarith) Z (subset_closure hx),
      max_eq_left (Z.positive_u x hx).le]
  have hv:IsH01Poisson D.region (fun x=>a x*u x+f x) w:=by
    apply isH01Poisson_source_congr D.isOpen hV
    intro x hx
    dsimp only [a,w,f,u]
    rw [A.hdk,A.hdp,hκ,one_mul,←(hZ x hx).1,max_eq_left (Z.positive_u x hx).le]
  have hsum:=isH01Poisson_smul D.isOpen (RadialPower.SignedGreen.isH01Poisson_add D.isOpen hu hv) (1/2)
  have hmean:IsH01Poisson D.region (fun x=>a x*((u x+w x)/2)+f x) (fun x=>(u x+w x)/2):=by
    convert! hsum using 1 <;> (funext x;ring)
  exact scalar_multiplier_form D hp Z ((A.d (κ,ξ)).testingWeight χ)
    (fun i=>ClassicalH01.continuous_closed_memLp_two D
      (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn) t.2 hmean

end PlanarArxiv.GroundStateEnergy
