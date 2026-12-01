import LinearMatchedDilationFlux
import LinearDiskMeasure
import ResidualProjectionPositiveActual
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectedLinear RadialPower.Geometric RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact testing against both genuine finite-exponent matched dilation
fields. No equality of the two finite matching profiles is assumed. -/
theorem matched_spectral_dilation_identity {Ω:Set E} (ho:IsOpen Ω)
    {N:ℕ} (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (hp2:2<p) (hq2:2<κ*p)
    (ξ:Fin N→E) (z:Fin N→ℝ×ℝ) (i:Fin N) {R:ℝ} (hR:0<R)
    (hball:Metric.closedBall (ξ i) R⊆Ω) {e a:E→ℝ} (lam:ℝ)
    (he:ContDiffOn ℝ 2 e Ω) (ha:ContinuousOn a (Metric.closedBall (ξ i) R))
    (hPDE:∀x∈Metric.closedBall (ξ i) R,-Laplacian.laplacian e x=lam*(a x*e x)) :
    let Su:=matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
    let Sv:=matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
    let A0:=fun x=>p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)
    let B0:=fun x=>(κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)
    (Su (physicalCircle (ξ i) R 0)+Sv (physicalCircle (ξ i) R 0))*
        (lam*(∫x in Metric.ball (ξ i) R,a x*e x))+
      (∫θ in -Real.pi..Real.pi,R*(e (physicalCircle (ξ i) R θ)*
        fderiv ℝ Sv (physicalCircle (ξ i) R θ) (physicalNormal θ)+
        e (physicalCircle (ξ i) R θ)*fderiv ℝ Su (physicalCircle (ξ i) R θ) (physicalNormal θ))) =
      (lam-1)*(∫x in Metric.ball (ξ i) R,a x*e x*(Su x+Sv x))+
        (∫x in Metric.ball (ξ i) R,(a x-A0 x)*Sv x*e x+(a x-B0 x)*Su x*e x) := by
  intro Su Sv A0 B0
  have hs:=actual_matched_dilation_equations p κ hp hq hp2 hq2 ξ z i
  have hec:=he.continuousOn.mono hball
  have hSc:ContinuousOn Su (Metric.closedBall (ξ i) R):=hs.1.continuous.continuousOn
  have hTc:ContinuousOn Sv (Metric.closedBall (ξ i) R):=hs.2.1.continuous.continuousOn
  obtain ⟨hcu,hcv⟩:=RadialPower.Residual.matched_cells_contDiff_two p κ hp hq ξ z i
  have hAc:Continuous A0:=
    ((hcv.continuous.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).const_mul p
  have hBc:Continuous B0:=
    ((hcu.continuous.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).const_mul (κ*p)
  have hI:IntegrableOn (fun x=>a x*e x*(Su x+Sv x)) (Metric.closedBall (ξ i) R):=
    ((ha.mul hec).mul (hSc.add hTc)).integrableOn_compact (isCompact_closedBall _ _)
  have hJ:IntegrableOn (fun x=>(a x-A0 x)*Sv x*e x+(a x-B0 x)*Su x*e x)
      (Metric.closedBall (ξ i) R):=
    ((((ha.sub hAc.continuousOn).mul hTc).mul hec).add
      (((ha.sub hBc.continuousOn).mul hSc).mul hec)).integrableOn_compact (isCompact_closedBall _ _)
  have hh:=matched_dilation_weighted_mass_identity ho p κ hp hq hp2 hq2 ξ z i hR hball
    he he hPDE hPDE (A:=fun x=>lam*a x) (B:=fun x=>lam*a x)
    (h1:=fun _=>0) (h2:=fun _=>0) (fun _ _=>by ring) (fun _ _=>by ring)
  dsimp only at hh
  have hi:(∫x in Metric.closedBall (ξ i) R,
      Sv x*0+Su x*0+(lam*a x-A0 x)*Sv x*e x+(lam*a x-B0 x)*Su x*e x)=
      (lam-1)*(∫x in Metric.closedBall (ξ i) R,a x*e x*(Su x+Sv x))+
      (∫x in Metric.closedBall (ξ i) R,(a x-A0 x)*Sv x*e x+(a x-B0 x)*Su x*e x):=by
    rw [←integral_const_mul,←integral_add (hI.const_mul (lam-1)) hJ]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by ring)
  change _=∫x in Metric.closedBall (ξ i) R,
    Sv x*0+Su x*0+(lam*a x-A0 x)*Sv x*e x+(lam*a x-B0 x)*Su x*e x at hh
  rw [hi] at hh
  simp only [physical_ball_restrict_eq,integral_const_mul] at hh
  convert! hh using 1; ring

end PlanarArxiv.GroundStateEnergy
