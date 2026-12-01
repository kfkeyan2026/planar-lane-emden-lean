import OwnMassGreenLocalizedPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.OwnMassGreen
open EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem local_bounded_log_potential {Ω A : Set Plane} {f : Plane→ℝ}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A) {x : Plane} {R ρ M : ℝ}
    (hR : 0<R) (hρ : 0<ρ) (hM : 0≤M) (hsub : Ω⊆ball x R)
    (hf : IntegrableOn f Ω) (hf0 : ∀y∈Ω,0≤f y)
    (hnear : ∀y∈Ω∩A,f y≤M) (hfar : ∀y∈Ω\A,ρ≤‖x-y‖)
    (hi : IntegrableOn (fun y=>Real.log (R/‖x-y‖)*f y) Ω) :
    (∫y in Ω,Real.log (R/‖x-y‖)*f y) ≤
      (2*Real.pi*R^2)*M+max (Real.log (R/ρ)) 0*(∫y in Ω,f y) := by
  have hk := logarithmic_ball_translated hR (by norm_num : (0:ℝ)<1) x
  simp only [Real.rpow_one,one_mul] at hk
  have hk0 : ∀y∈ball x R,0≤Real.log (R/‖x-y‖) := by
    intro y hy
    apply logarithmic_kernel_nonneg hR
    exact (show ‖x-y‖<R by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy).le
  have hNI : (∫y in Ω∩A,Real.log (R/‖x-y‖)*f y)≤(2*Real.pi*R^2)*M := by
    calc
      _ ≤ ∫y in Ω∩A,Real.log (R/‖x-y‖)*M := by
        apply setIntegral_mono_on (hi.mono_set inter_subset_left)
          ((hk.1.mono_set (inter_subset_left.trans hsub)).mul_const M) (hΩ.inter hA)
        intro y hy
        exact mul_le_mul_of_nonneg_left (hnear y hy) (hk0 y (hsub hy.1))
      _ = (∫y in Ω∩A,Real.log (R/‖x-y‖))*M := integral_mul_const _ _
      _ ≤ (∫y in ball x R,Real.log (R/‖x-y‖))*M := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact setIntegral_mono_set hk.1 (ae_restrict_of_forall_mem measurableSet_ball hk0)
          (Eventually.of_forall (inter_subset_left.trans hsub))
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.2 hM
  let b := max (Real.log (R/ρ)) 0
  have hb : 0≤b := le_max_right _ _
  have hFI : (∫y in Ω\A,Real.log (R/‖x-y‖)*f y)≤b*(∫y in Ω,f y) := by
    calc
      _ ≤ ∫y in Ω\A,b*f y := by
        apply setIntegral_mono_on (hi.mono_set sdiff_subset)
          ((hf.mono_set sdiff_subset).const_mul b) (hΩ.diff hA)
        intro y hy
        apply mul_le_mul_of_nonneg_right _ (hf0 y hy.1)
        apply le_trans _ (le_max_left _ _)
        exact Real.log_le_log (div_pos hR (hρ.trans_le (hfar y hy)))
          (div_le_div_of_nonneg_left hR.le hρ (hfar y hy))
      _ = b*(∫y in Ω\A,f y) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hf (ae_restrict_of_forall_mem hΩ hf0)
          (Eventually.of_forall sdiff_subset)) hb
  rw [←integral_inter_add_sdiff hA hi]
  exact add_le_add hNI hFI

/-- True original PDE potentials with a bounded near source and its exact
far L1 mass. The containing radius is selected only from the domain. -/
theorem actual_local_bounded_potential (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃R : ℝ,0<R ∧ ∀{p q : ℝ},2≤p → 2≤q → ∀Z : Solution D p q,
      ∀A : Set Plane,MeasurableSet A → ∀ρ>0,∀x∈closure D.region,
      (∀y∈D.region\A,ρ≤‖x-y‖) → ∀M≥0,
      ((∀y∈D.region∩A,(Z.v y)^p≤M) →
        Z.u x≤R^2*M+(max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.v y)^p)) ∧
      ((∀y∈D.region∩A,(Z.u y)^q≤M) →
        Z.v x≤R^2*M+(max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.u y)^q)) := by
  obtain ⟨R,hR,hdiam,hpot⟩ := actual_solution_logarithmic_potential_bound D hg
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

end PlanarPDE.OwnMassGreen
