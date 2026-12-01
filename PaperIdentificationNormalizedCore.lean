import PaperIdentificationTruncatedPotential
import PaperIdentificationPhysicalError

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

/-- The exact normalized actual Green formula on a buffered physical
core. Its regular and distant part is the same quantity used by the
physical cutoff estimate. -/
theorem normalized_source_core_identity (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a ξ:Plane} {ρ r p q δ A B:ℝ}
    (hρ:0<ρ) (hr:0<r) (hrρ:4*r≤ρ)
    (hball:closedBall a (4*ρ)⊆D.region) (hξ:ξ∈ball a ρ)
    (hp:0<p) (hδ:0<δ) (hA:0<A) (hB:0<B) (hbal:δ^2*q*B^p/A=1)
    (w:Plane→ℝ) (hf:ContinuousOn (fun z=>(w z)^p) (closure D.region))
    (hw:∀z∈D.region,0≤w z) (y:Plane) (hy:‖y‖≤2*r/δ) :
    (q/A)*(potential D hg (fun z=>(w z)^p) (ξ+δ • y)-potential D hg (fun z=>(w z)^p) ξ)=
      bridgePotential ((ball (0:Plane) (4*r/δ)).indicator
        (fun z=>RadialPower.powerSource p (p*(w (ξ+δ • z)/B-1)))) y+
      (q/A)*(bridgePotential (farTranslatedSource D.region ξ r (fun z=>(w z)^p)) (δ • y)-
        (regularSourceIntegral D hg (fun z=>(w z)^p) (ξ+δ • y)-
          regularSourceIntegral D hg (fun z=>(w z)^p) ξ)) := by
  have hξt:=mem_ball.mp hξ
  have hcore : ball ξ (4*r)⊆D.region := by
    intro z hz
    apply hball
    have hh:=dist_triangle z ξ a
    have hzt:=mem_ball.mp hz
    exact mem_closedBall.mpr (by linarith)
  have hξ3 : ξ∈closedBall a (3*ρ) :=
    ball_subset_closedBall (ball_subset_ball (by linarith : ρ≤3*ρ) hξ)
  have hx3 : ξ+δ • y∈closedBall a (3*ρ) := by
    have hyt:δ*‖y‖≤2*r:=by nlinarith [(le_div_iff₀ hδ).mp hy]
    have hh:=dist_triangle (ξ+δ • y) ξ a
    have hdx:dist (ξ+δ • y) ξ=δ*‖y‖:=by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    rw [hdx] at hh
    exact mem_closedBall.mpr (by linarith)
  have he:=(centered_green_source_local_decomposition D hg hρ hball hf hx3 hξ3 hcore).2.2
  have hn:=normalized_truncated_power_potential hp hδ hA hB hbal w ξ y
    (fun z hz=>hw z (hcore hz))
  have hfar:=farTranslatedSource_potential D.region D.isOpen.measurableSet ξ (δ • y) r (fun z=>(w z)^p)
  rw [he,hn,hfar]
  ring

end PlanarArxiv.Multicore
