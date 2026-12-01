import PaperAnnulusCircleSymmetry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
open RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

theorem crossStress_isometry (e:E≃ₗᵢ[ℝ]E) (a b n:E):
    crossStress (e a) (e b) (e n)=e (crossStress a b n):=by
  simp only [crossStress,e.inner_map_map,map_sub,map_add,map_smul]

private def forceIntegrand (p q:ℝ) (u v:E→ℝ) (ξ:E) (R:ℝ) (n:E):E:=
  let x:=ξ+R • n
  crossStress (DeGiorgi.smoothGradField u x) (DeGiorgi.smoothGradField v x) n+
    nonlinearEnergy p q u v x • n

theorem nonlinearForce_isometry (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    (p q:ℝ) (u v u' v':E→ℝ) (ξ:E) (R:ℝ)
    (hc:∀θ,ξ+R • circleNormal θ∈D.region)
    (hu:EqOn (u'∘e) u D.region) (hv:EqOn (v'∘e) v D.region)
    (hdu:DifferentiableOn ℝ u' D.region) (hdv:DifferentiableOn ℝ v' D.region):
    nonlinearForce p q u' v' (e ξ) R=e (nonlinearForce p q u v ξ R):=by
  let f:=forceIntegrand p q u v ξ R
  let g:=forceIntegrand p q u' v' (e ξ) R
  have hpoint (θ:ℝ):g (e (circleNormal θ))=e (f (circleNormal θ)):=by
    let x:=ξ+R • circleNormal θ
    have hx:x∈D.region:=hc θ
    have h₁:=gradient_at_symmetry e u u' ((hdu _ ((he _).mp hx)).differentiableAt
      (D.isOpen.mem_nhds ((he _).mp hx))) (hu.eventuallyEq_of_mem (D.isOpen.mem_nhds hx))
    have h₂:=gradient_at_symmetry e v v' ((hdv _ ((he _).mp hx)).differentiableAt
      (D.isOpen.mem_nhds ((he _).mp hx))) (hv.eventuallyEq_of_mem (D.isOpen.mem_nhds hx))
    have hx':e ξ+R • e (circleNormal θ)=e x:=by simp [x]
    have hU:u' (e x)=u x:=hu hx
    have hV:v' (e x)=v x:=hv hx
    simp only [g,f,forceIntegrand,hx',h₁,h₂,nonlinearEnergy,hU,hV,crossStress_isometry,map_add,map_smul]
    rfl
  unfold nonlinearForce
  rw [map_smul]
  congr 1
  change (∫θ in -Real.pi..Real.pi,g (circleNormal θ))=e (∫θ in -Real.pi..Real.pi,f (circleNormal θ))
  rw [←circle_direction_integral_isometry e g]
  exact (intervalIntegral.integral_congr (g:=fun θ=>e.toLinearIsometry (f (circleNormal θ)))
    (fun θ _=>hpoint θ)).trans (e.toLinearIsometry.intervalIntegral_comp_comm _)

end PlanarArxiv.AnnularGreen
