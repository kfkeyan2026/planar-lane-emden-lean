import PaperAnnulusCorrectionData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarPDE.AnnulusNonuniqueness PlanarArxiv.Construction
open RadialPower.NonlinearFixedPoint RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

theorem transported_correction_solves {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (e:E≃ₗᵢ[ℝ]E)
    (he:∀x,x∈D.region↔e x∈D.region) (σ:Equiv.Perm (Fin N)) {k₀ k₁ ρ H Cg m η M Cc p:ℝ}
    {χ:ℝ→ℝ} (hχ:Continuous χ) {K:Set (Fin N→E)}:
    let hb:=D.compact.isBounded.subset subset_closure
    ∀(A:ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
      (κ:Icc k₀ k₁) (ξ ζ:K), (∀i,ζ.val i=e (ξ.val (σ i)))→
      let d:=A.d (κ,ξ)
      let d':=A.d (κ,ζ)
      let z:=pullPair D e he (A.z (κ,ζ))
      let F:=correctionForcing d z
      d'.z=d.z∘σ→d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) (pullMultipliers e σ (A.c (κ,ζ))):=by
  intro hb A κ ξ ζ hc d d' z F hz
  let z':=A.z (κ,ζ)
  let G:=correctionForcing d' z'
  let δ:=fun (j:Fin N)=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
  let Q:=fun (ij:Fin N×Fin 2)=>translationTestingWeight χ (δ ij.1) (ξ.val ij.1) ij.2
  let Q':=fun (ij:Fin N×Fin 2)=>translationTestingWeight χ (δ (σ ij.1)) (e (ξ.val (σ ij.1))) ij.2
  have hQ:d.testingWeight χ=Q:=by
    funext i
    simp only [ActualLinearBackground.testingWeight,Q,δ,d,A.hdx]
  have hQ':d'.testingWeight χ=Q':=by
    funext i
    simp only [ActualLinearBackground.testingWeight,Q',δ,hz,Function.comp_apply,d,d',A.hdp,A.hdk,A.hdx,hc]
  have hsrc:ContinuousCoupledSolution D.region d'.potentialU d'.potentialV Q'
      (closedDatumExtension G.1) (closedDatumExtension G.2)
      (closedDatumExtension z'.1) (closedDatumExtension z'.2) (A.c (κ,ζ)):=by
    rw [←hQ']
    exact A.solution (κ,ζ)
  obtain ⟨hF,hG⟩:=correctionForcing_transport A κ ξ ζ e he σ hc hz z'
  have hpot:=background_fields_isometric D hg e he σ A κ ξ ζ hc hz
  obtain ⟨h₁,h₂⟩:=potential_continuous_pair d
  obtain ⟨h₁',h₂'⟩:=potential_continuous_pair d'
  change ContinuousCoupledSolution D.region d.potentialU d.potentialV (d.testingWeight χ) _ _ _ _ _
  rw [hQ]
  exact coupled_weak_transport D hg e he σ χ hχ δ ξ.val (A.c (κ,ζ)) h₁ h₁' h₂ h₂'
    (closedDatumExtension F.1).continuous.continuousOn (closedDatumExtension G.1).continuous.continuousOn
    (closedDatumExtension F.2).continuous.continuousOn (closedDatumExtension G.2).continuous.continuousOn
    (closedDatumExtension z.1).continuous.continuousOn (closedDatumExtension z.2).continuous.continuousOn
    (fun _ hx=>(hpot _ (subset_closure hx)).2.2.2.2.1)
    (fun _ hx=>(hpot _ (subset_closure hx)).2.2.2.2.2)
    (hF.mono subset_closure) (hG.mono subset_closure)
    (pullClosed_extension D e he z'.1) (pullClosed_extension D e he z'.2) hsrc

end PlanarArxiv.AnnularGreen
