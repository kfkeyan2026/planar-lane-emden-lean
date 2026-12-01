import PaperKSPeakMass
import PaperKSActualGreenBall
import PaperKSPeakAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Metric MeasureTheory
namespace PlanarArxiv.KS
open PlanarPDE PlanarPDE.NormalizedBoundary

/-- The actual original PDE, without any energy assumption, gives a
uniform bound for both peaks when the exponents are comparable. -/
theorem original_comparable_peak_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {K:ℝ} (hK:1≤K) :
    ∃C>0,∀p q:ℝ,2≤p→2≤q→p≤K*q→q≤K*p→∀Z:Solution D p q,
      peak D Z.u≤C ∧peak D Z.v≤C := by
  obtain ⟨B,hB,hbudget⟩ := uniform_source_integrals D hg hconn
  obtain ⟨δ,τ,hδ,hτ,hnear⟩ := actual_near_peak_balls D hg
  obtain ⟨C,hC,hbound⟩ := KSPeakAlgebra.uniform_peak_bound
    (2*B/(Real.pi*τ)) (τ/8) (δ^2/τ) 0 K
    (by positivity) (by positivity) (by positivity) (by norm_num) hK
  refine ⟨C,hC,?_⟩
  intro p q hp hq hpq hqp Z
  obtain ⟨ξ,r,_hξ,_hmax,hball,hr,hrδ,hrs,hfloor⟩ := hnear p q hp hq Z
  obtain ⟨ζ,s,_hζ,_hmax',hball',hs,hsδ,hss,hfloor'⟩ := hnear q p hq hp Z.exchange
  have hsub : ball ξ r⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hsub' : ball ζ s⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball'
  have hbud := hbudget p q hp hq Z
  have hm := peak_power_mass_of_ball D Z hp hq hτ hr hsub hrs hfloor hbud.2
  have hn := peak_power_mass_of_ball D Z.exchange hq hp hτ hs hsub' hss hfloor' hbud.1
  have hgM := GreenOperator.solution_cross_log_lower D hg (by linarith : 0<p)
    (by linarith : 0<q) Z hδ hτ hs hsδ hball' hss hfloor'
  have hgN := GreenOperator.solution_cross_log_lower D hg (by linarith : 0<q)
    (by linarith : 0<p) Z.exchange hδ hτ hr hrδ hball hrs hfloor
  exact hbound p q (peak D Z.u) (peak D Z.v) hp hq
    (peak_pos D Z.continuous_u Z.positive_u) (peak_pos D Z.continuous_v Z.positive_v)
    hpq hqp hm hn (by simpa only [add_zero] using hgM)
      (by simpa only [Solution.exchange,add_zero] using hgN)

end PlanarArxiv.KS
