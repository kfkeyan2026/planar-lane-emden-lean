import PaperIdentificationNormalizedCore

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

/-- A normalized actual Green solution has the exact truncated potential
plus a globally continuous centered physical error. Its uniform bound is
derived from the genuine total source mass. -/
theorem normalized_actual_green_cutoff (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a:Plane} {ρ r:ℝ} (hρ:0<ρ) (hr:0<r) (hrρ:4*r≤ρ)
    (hball:closedBall a (4*ρ)⊆D.region) :
    ∃C>0,∀ξ∈ball a ρ,∀p q δ A B M:ℝ,
      0<p→0<q→0<δ→0<A→0<B→0≤M→δ^2*q*B^p/A=1→
      ∀w u:Plane→ℝ,ContinuousOn w (closure D.region)→
      (∀z∈D.region,0≤w z)→
      EqOn u (potential D hg (fun z=>(w z)^p)) (closure D.region)→
      (q/A)*(∫z in D.region,(w z)^p)≤M→
      ∃h:Plane→ℝ,Continuous h ∧ h 0=0 ∧ DifferentiableAt ℝ h 0 ∧
        (∀y,‖y‖≤2*r/δ→
          q*(u (ξ+δ • y)/A-1)-q*(u ξ/A-1)=
          bridgePotential ((ball (0:Plane) (4*r/δ)).indicator
            (fun z=>RadialPower.powerSource p (p*(w (ξ+δ • z)/B-1)))) y+h y) ∧
        (∀y,|h y|≤C*M*min (δ*‖y‖) 1) ∧ ‖fderiv ℝ h 0‖≤C*M*δ := by
  obtain ⟨C,hC,hcut⟩:=physical_green_error_cutoff D hg hρ hr hrρ hball
  refine ⟨C,hC,?_⟩
  intro ξ hξ p q δ A B M hp hq hδ hA hB hM hbal w u hw hw0 hrep hbudget
  have hsource:ContinuousOn (fun z=>(w z)^p) (closure D.region):=
    hw.rpow_const (fun _ _=>Or.inr hp.le)
  have hmass:(∫z in D.region,|(w z)^p|)=(∫z in D.region,(w z)^p) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
    exact abs_of_nonneg (Real.rpow_nonneg (hw0 z hz) _)
  obtain ⟨h,hc,h0,hd,he,hb,hder⟩:=hcut ξ hξ (fun z=>(w z)^p) hsource (q/A) M δ
    (div_pos hq hA).le hM hδ (by rw [hmass]; exact hbudget)
  refine ⟨h,hc,h0,hd,?_,hb,hder⟩
  intro y hy
  have hξt:=mem_ball.mp hξ
  have hξD:ξ∈D.region:=hball (mem_closedBall.mpr (by linarith))
  have hxD:ξ+δ • y∈D.region := by
    apply hball
    have hh:=dist_triangle (ξ+δ • y) ξ a
    have hdx:dist (ξ+δ • y) ξ=δ*‖y‖:=by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    rw [hdx] at hh
    have hyt:δ*‖y‖≤2*r:=by nlinarith [(le_div_iff₀ hδ).mp hy]
    exact mem_closedBall.mpr (by linarith)
  have hid:=normalized_source_core_identity D hg hρ hr hrρ hball hξ hp hδ hA hB hbal
    w hsource hw0 y hy
  rw [←hrep (subset_closure hxD),←hrep (subset_closure hξD),←he y hy] at hid
  calc
    _ = (q/A)*(u (ξ+δ • y)-u ξ) := by ring
    _ = _ := hid

end PlanarArxiv.Multicore
