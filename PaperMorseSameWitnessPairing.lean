import PaperMorseTangentTesting
import PaperConstructedNondegenerateChosenFamily
import PaperMorseEigenfunctionNormalization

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

theorem actual_center_tangent_pairing_of_weak (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M C p χ K)
    {G:(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ)} {hχ:ContDiff ℝ 2 χ}
    (B:NondegenerateActualFamily A G hχ) (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1)
    (ξ:K) (hξ:(ξ:Fin N→E)∈interior K) (hc:(A.a (κ,ξ)).c=0)
    (hp:2≤p) (Z:Solution D p p)
    (hZ:∀x∈D.region,Z.u x=(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x ∧
      Z.v x=(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x)
    (e:E→ℝ) (lam:ℝ) (hec:ContinuousOn e (closure D.region))
    (hw:IsH01Poisson D.region (fun x=>lam*(p*(Z.u x)^(p-1)*e x)) e)
    (v:Fin N→E):
    let t:=fderiv ℝ (B.T κ) ξ v
    (lam-1)*(∫x in D.region,p*(Z.u x)^(p-1)*e x*
      (closedDatumExtension t.1.1 x+closedDatumExtension t.1.2 x))=
      2*∑i,t.2 i*(∫x in D.region,(A.d (κ,ξ)).testingWeight χ i x*e x):=by
  intro t
  obtain ⟨_,_,_,_,hU,hV⟩:=B.tangent κ ξ hξ hc v
  have ha:ContinuousOn (fun x=>p*(Z.u x)^(p-1)) (closure D.region):=
    (Z.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul _
  apply coupled_tangent_eigenfunction_pairing D t.2 ((A.d (κ,ξ)).testingWeight χ) ha hec
    (closedDatumExtension t.1.1).continuous.continuousOn (closedDatumExtension t.1.2).continuous.continuousOn
    (fun i=>(translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn) hw
  · apply isH01Poisson_source_congr D.isOpen hU
    intro x hx
    dsimp only
    rw [A.hdp,←(hZ x hx).2,←equal_exponent_components D (by linarith) Z (subset_closure hx),
      max_eq_left (Z.positive_u x hx).le]
  · apply isH01Poisson_source_congr D.isOpen hV
    intro x hx
    dsimp only
    rw [A.hdk,A.hdp,hκ,one_mul,←(hZ x hx).1,max_eq_left (Z.positive_u x hx).le]

end PlanarArxiv.GroundStateEnergy
