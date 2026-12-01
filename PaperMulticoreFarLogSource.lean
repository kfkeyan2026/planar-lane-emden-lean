import PaperMulticoreCenteredPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

theorem log_distance_difference_far {x ξ z : Plane} {r : ℝ}
    (hr : 0<r) (hx : ‖x-ξ‖≤r) (hz : 2*r≤‖ξ-z‖) :
    |Real.log ‖ξ-z‖-Real.log ‖x-z‖|≤Real.log 2 := by
  have ht := norm_sub_le_norm_sub_add_norm_sub ξ x z
  have ht' := norm_sub_le_norm_sub_add_norm_sub x ξ z
  rw [norm_sub_rev ξ x] at ht
  have ha : 0<‖ξ-z‖ := by linarith
  have hb : 0<‖x-z‖ := by linarith
  have hab : ‖ξ-z‖≤2*‖x-z‖ := by linarith
  have hba : ‖x-z‖≤2*‖ξ-z‖ := by linarith
  have h₁ := Real.log_le_log ha hab
  have h₂ := Real.log_le_log hb hba
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hb.ne'] at h₁
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) ha.ne'] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Sources outside twice the observation radius contribute only a
uniform constant times their genuine total mass to the centered kernel. -/
theorem centered_potential_local_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {L : Set Plane} (hL : IsCompact L) (hLD : L⊆D.region) :
    ∃C>0,∀f:Plane→ℝ,ContinuousOn f (closure D.region)→(∀z∈D.region,0≤f z)→
      ∀x∈L,∀ξ∈L,∀r>0,‖x-ξ‖≤r→ball ξ (2*r)⊆D.region→
      IntegrableOn (fun z=>(Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)*f z) (ball ξ (2*r)) ∧
      |(potential D hg f x-potential D hg f ξ)-
        (∫z in ball ξ (2*r),(Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)*f z)|≤
        C*(∫z in D.region,f z) := by
  obtain ⟨C,hC,hbound⟩ := centered_potential_regular_bound D hg hL hLD
  let b := Real.log 2/(2*Real.pi)
  have hb : 0≤b := div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  refine ⟨C+b,by positivity,?_⟩
  intro f hf hf0 x hx ξ hξ r hr hxr hball
  obtain ⟨hi,hiB⟩ := hbound f hf hf0 x hx ξ hξ
  let B := fun z:Plane=>(Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)*f z
  have hfi : IntegrableOn f D.region :=
    (hf.integrableOn_compact D.compact).mono_set subset_closure
  have hfar : |∫z in D.region\ball ξ (2*r),B z|≤b*(∫z in D.region,f z) := by
    rw [←Real.norm_eq_abs]
    calc
      ‖∫z in D.region\ball ξ (2*r),B z‖≤∫z in D.region\ball ξ (2*r),‖B z‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫z in D.region\ball ξ (2*r),b*f z := by
        apply setIntegral_mono_on (hi.mono_set sdiff_subset).norm
          ((hfi.mono_set sdiff_subset).const_mul b) (D.isOpen.measurableSet.diff measurableSet_ball)
        intro z hz
        have hdist : 2*r≤‖ξ-z‖ := by
          simpa only [mem_ball,not_lt,dist_eq_norm,norm_sub_rev] using hz.2
        dsimp [B,b]
        rw [abs_mul,abs_div,abs_of_pos (by positivity : 0<2*Real.pi),
          abs_of_nonneg (hf0 z hz.1)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (log_distance_difference_far hr hxr hdist) (by positivity))
          (hf0 z hz.1)
      _ = b*(∫z in D.region\ball ξ (2*r),f z) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hfi (ae_restrict_of_forall_mem D.isOpen.measurableSet hf0)
          (Eventually.of_forall sdiff_subset)) hb
  have hsplit := integral_inter_add_sdiff (f:=B) (s:=D.region)
    (t:=ball ξ (2*r)) measurableSet_ball hi
  rw [inter_eq_right.mpr hball] at hsplit
  refine ⟨hi.mono_set hball,?_⟩
  have hid : (potential D hg f x-potential D hg f ξ)-(∫z in ball ξ (2*r),B z)=
      ((potential D hg f x-potential D hg f ξ)-(∫z in D.region,B z))+
        (∫z in D.region\ball ξ (2*r),B z) := by linarith [hsplit]
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add hiB hfar).trans_eq (by ring))

end PlanarArxiv.Multicore
