import PaperClassicalPotential
import OwnMassGreenLocalizedPotential
import OwnMassGreenBoundedPotential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.EnergyGrowth PlanarPDE.OwnMassGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology
namespace PlanarArxiv.Regularity
theorem actual_local_power_potential_bounds (D : Domain)
    :
    ∃R C : ℝ,0<R ∧ 0<C ∧
      (∀x∈closure D.region,∀y∈closure D.region,‖x-y‖<R) ∧
      ∀{p q : ℝ},2≤p → 2≤q → ∀Z : Solution D p q,
      ∀A : Set Plane,MeasurableSet A → ∀ρ>0,∀x∈closure D.region,
      (∀y∈D.region\A,ρ≤‖x-y‖) →
      Z.u x ≤ C*(p+1)*(∫y in D.region∩A,(Z.v y)^(p+1))^(p/(p+1)) +
        (max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.v y)^p) ∧
      Z.v x ≤ C*(q+1)*(∫y in D.region∩A,(Z.u y)^(q+1))^(q/(q+1)) +
        (max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.u y)^q) := by
  obtain ⟨R,hR,hdiam,hpot⟩ := actual_solution_logarithmic_potential_bound D
  obtain ⟨C,hC,hkernel⟩ := logarithmic_kernel_holder_data hR
  refine ⟨R,C/(2*Real.pi),hR,by positivity,hdiam,?_⟩
  intro p q hp hq Z A hA ρ hρ x hx hfar
  have hsub : D.region⊆ball x R := by
    intro y hy
    simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hdiam x hx y (subset_closure hy)
  have hbound (w : Plane→ℝ) (hw : ContinuousOn w (closure D.region))
      (hpos : ∀y∈D.region,0<w y) (b : ℝ) (hb : 2≤b)
      (hi : IntegrableOn (fun y=>(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) D.region) :
      (∫y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) ≤
        (C/(2*Real.pi))*(b+1)*(∫y in D.region∩A,(w y)^(b+1))^(b/(b+1)) +
        (max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(w y)^b) := by
    have hraw : IntegrableOn (fun y=>Real.log (R/‖x-y‖)*(w y)^b) D.region := by
      apply (hi.const_mul (2*Real.pi)).congr
      apply Eventually.of_forall
      intro y
      field_simp
    have hh := localized_raw_power_potential_bound D hw hpos hb hR hρ
      (fun B z hB hBr=>hkernel B z (b+1) (by linarith) hB hBr) hA hsub hfar hraw
    have he : (∫y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) =
        (∫y in D.region,Real.log (R/‖x-y‖)*(w y)^b)/(2*Real.pi) := by
      simp_rw [div_mul_eq_mul_div]
      exact integral_div _ _
    rw [he]
    have hd := div_le_div_of_nonneg_right hh (show 0≤2*Real.pi by positivity)
    exact hd.trans_eq (by ring)
  obtain ⟨hu,hv⟩ := hpot (by linarith : 1<p) (by linarith : 1<q) Z x hx
  exact ⟨hu.2.trans (hbound Z.v Z.continuous_v Z.positive_v p hp hu.1),
    hv.2.trans (hbound Z.u Z.continuous_u Z.positive_u q hq hv.1)⟩


theorem actual_local_bounded_potential (D : Domain)
    :
    ∃R : ℝ,0<R ∧ ∀{p q : ℝ},2≤p → 2≤q → ∀Z : Solution D p q,
      ∀A : Set Plane,MeasurableSet A → ∀ρ>0,∀x∈closure D.region,
      (∀y∈D.region\A,ρ≤‖x-y‖) → ∀M≥0,
      ((∀y∈D.region∩A,(Z.v y)^p≤M) →
        Z.u x≤R^2*M+(max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.v y)^p)) ∧
      ((∀y∈D.region∩A,(Z.u y)^q≤M) →
        Z.v x≤R^2*M+(max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.u y)^q)) := by
  obtain ⟨R,hR,hdiam,hpot⟩ := actual_solution_logarithmic_potential_bound D
  refine ⟨R,hR,?_⟩
  intro p q hp hq Z A hA ρ hρ x hx hfar M hM
  have hsub : D.region⊆ball x R := by
    intro y hy
    simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hdiam x hx y (subset_closure hy)
  have hbound (w : Plane→ℝ) (hw : ContinuousOn w (closure D.region))
      (hw0 : ∀y∈D.region,0<w y) {b : ℝ} (hb : 0≤b)
      (hi : IntegrableOn (fun y=>(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) D.region)
      (hne : ∀y∈D.region∩A,(w y)^b≤M) :
      (∫y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b)≤
        R^2*M+(max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(w y)^b) := by
    have hf : IntegrableOn (fun y=>(w y)^b) D.region :=
      ((hw.rpow_const (fun _ _=>Or.inr hb)).integrableOn_compact D.compact).mono_set subset_closure
    have hraw : IntegrableOn (fun y=>Real.log (R/‖x-y‖)*(w y)^b) D.region := by
      apply (hi.const_mul (2*Real.pi)).congr
      apply Eventually.of_forall
      intro y
      field_simp
    have hh := local_bounded_log_potential D.isOpen.measurableSet hA hR hρ hM hsub hf
      (fun y hy=>Real.rpow_nonneg (hw0 y hy).le _) hne hfar hraw
    have he : (∫y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b)=
        (∫y in D.region,Real.log (R/‖x-y‖)*(w y)^b)/(2*Real.pi) := by
      simp_rw [div_mul_eq_mul_div]
      exact integral_div _ _
    rw [he]
    exact (div_le_div_of_nonneg_right hh (show 0≤2*Real.pi by positivity)).trans_eq
      (by field_simp)
  obtain ⟨hu,hv⟩ := hpot (by linarith : 1<p) (by linarith : 1<q) Z x hx
  exact ⟨fun hn=>hu.2.trans (hbound Z.v Z.continuous_v Z.positive_v (by linarith) hu.1 hn),
    fun hn=>hv.2.trans (hbound Z.u Z.continuous_u Z.positive_u (by linarith) hv.1 hn)⟩


end PlanarArxiv.Regularity
