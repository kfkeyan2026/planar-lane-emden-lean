import PaperMorseTranslationFlux
import PaperMorseEigenfunctionNormalization

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

/-- The same normalized representative of a true energy-space eigenvector
satisfies the translation identity on every closed disk inside the domain. -/
theorem physical_eigenvector_translation_flux (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {p:ℝ} (hp:2≤p)
    (Z:Solution D p p) (s:Energy D.isOpen) {μ:ℝ} (hμ:μ≠0)
    (he:weightU D Z hp s=μ • s) (hs:s≠0):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    ∃M>0,∃e:E→ℝ,e=ᵐ[volume.restrict D.region](fun x=>M⁻¹*j s x) ∧
      (∀x∈closure D.region,|e x|≤1) ∧(∃x∈D.region,|e x|=1) ∧
      ∀(ξ:E) (R:ℝ),0<R→Metric.closedBall ξ R⊆D.region→∀i:Fin 2,
        (∫θ in -Real.pi..Real.pi,R*(translationStress p Z.u e i 0 (physicalCircle ξ R θ)*Real.cos θ+
          translationStress p Z.u e i 1 (physicalCircle ξ R θ)*Real.sin θ))=
          (1-μ⁻¹)*(∫x in Metric.closedBall ξ R,(p*(Z.u x)^(p-1)*e x)*coordinatePartial Z.u i x):=by
  intro j
  obtain ⟨M,hM,e,he₀,_,he₂,_,_,heP,he₁,hemax⟩:=
    scalar_eigenfunction_sup_normalization D hg hp Z s hμ he hs
  refine ⟨M,hM,e,he₀,he₁,hemax,?_⟩
  intro ξ R hR hB i
  exact spectral_translation_pohozaev hR (fun x hx=>Z.smooth_u x (hB hx))
    (fun x hx=>(he₂ x (hB hx)).contDiffAt (D.isOpen.mem_nhds (hB hx)))
    (fun x hx=>Z.positive_u x (hB hx)) (fun x hx=>by
      rw [Z.equation_u x (hB hx),(equal_exponent_components D (by linarith) Z (subset_closure (hB hx))).symm])
    (fun x hx=>heP x (hB hx)) i

end PlanarArxiv.GroundStateEnergy
