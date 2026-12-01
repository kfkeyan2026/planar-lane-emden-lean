import PaperIdentificationSmallCenterSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A genuine core source may be tested against any bounded Lipschitz
physical function. Its integral differs from its mass times the value at
the physical center by O(delta^gamma), uniformly before the source. -/
theorem localized_source_test_estimate {m γ:ℝ}
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) :
    ∃K>0,∀δ C B R:ℝ,0<δ→0≤C→0≤B→0<R→
      ∀ξ:Plane,∀c θ:Plane→ℝ,AEStronglyMeasurable c volume→
      (∀z,|c z|≤C*(1+‖z‖)^(-m))→
      (∀z,z∉ball (0:Plane) (R/δ)→c z=0)→
      ContinuousOn θ (closedBall ξ R)→
      (∀x∈closedBall ξ R,|θ x|≤B)→
      (∀x∈closedBall ξ R,|θ x-θ ξ|≤B*‖x-ξ‖)→
      Integrable c ∧ Integrable (fun z=>θ (ξ+δ • z)*c z) ∧
      |(∫z,θ (ξ+δ • z)*c z)-θ ξ*(∫z,c z)|≤K*C*B*δ^γ := by
  obtain ⟨K,hK,hest⟩:=small_center_potential_bound hγ hγ1 hm
  obtain ⟨J,_hJ,hsrc⟩:=power_envelope_potential_bound (show 2 < m by linarith)
  refine ⟨2*K,by positivity,?_⟩
  intro δ C B R hδ hC hB hR ξ c θ hc hd hs hθ hθB hθL
  let S:=ball (0:Plane) (R/δ)
  let D:=S.indicator (fun z=>θ (ξ+δ • z)-θ ξ)
  have hmem {z:Plane} (hz:z∈S):ξ+δ • z∈closedBall ξ R:=by
    apply ball_subset_closedBall
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    simpa only [mul_comm] using (lt_div_iff₀ hδ).mp (mem_ball_zero_iff.mp hz)
  have hmap:Continuous (fun z:Plane=>ξ+δ • z):=by fun_prop
  have hDc:ContinuousOn (fun z=>θ (ξ+δ • z)-θ ξ) S:=
    (hθ.comp hmap.continuousOn
      (fun z hz=>hmem hz)).sub continuousOn_const
  have hDm:AEStronglyMeasurable D volume:=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hDc.aestronglyMeasurable measurableSet_ball)
  have hDb:∀z,|D z|≤(2*B)*min (δ*‖z‖) 1:=by
    intro z
    by_cases hz:z∈S
    · rw [show D z=θ (ξ+δ • z)-θ ξ from indicator_of_mem hz _]
      have hnorm:‖ξ+δ • z-ξ‖=δ*‖z‖:=by
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      have hL:=hθL _ (hmem hz)
      rw [hnorm] at hL
      have hU:|θ (ξ+δ • z)-θ ξ|≤2*B:=
        (abs_sub _ _).trans (by linarith [hθB _ (hmem hz),hθB ξ (mem_closedBall_self hR.le)])
      rw [mul_min_of_nonneg _ _ (by positivity : 0≤2*B),mul_one]
      exact le_min (hL.trans (by nlinarith [mul_nonneg hδ.le (norm_nonneg z)])) hU
    · rw [show D z=0 from indicator_of_notMem hz _,abs_zero]
      positivity
  have hp:=hest δ C (2*B) hδ.le hC (by positivity) c D hc hDm hd hDb
  have hi:Integrable c:=(hsrc C c hC hc (Eventually.of_forall hd)).1
  have he:(fun z=>θ (ξ+δ • z)*c z)=
      (fun z=>c z*D z)+(fun z=>θ ξ*c z):=by
    funext z
    simp only [Pi.add_apply]
    by_cases hz:z∈S
    · rw [show D z=θ (ξ+δ • z)-θ ξ from indicator_of_mem hz _]
      ring
    · rw [hs z hz]
      ring
  have hθi:Integrable (fun z=>θ (ξ+δ • z)*c z):=by
    rw [he]
    exact hp.1.add (hi.const_mul _)
  have habs:(∫z,|c z*D z|)≤∫z,(1+|Real.log ‖z‖|)*|c z*D z|:=by
    apply integral_mono hp.1.norm hp.2.1
    intro z
    change ‖c z*D z‖≤(1+|Real.log ‖z‖|)*|c z*D z|
    rw [Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (Real.log ‖z‖)) (abs_nonneg (c z*D z))]
  have hbound:|∫z,c z*D z|≤K*C*(2*B)*δ^γ:=by
    have hh:|∫z,c z*D z|≤∫z,|c z*D z|:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z=>c z*D z)
    exact hh.trans (habs.trans hp.2.2.1)
  refine ⟨hi,hθi,?_⟩
  rw [he]
  change |(∫z,c z*D z+θ ξ*c z)-θ ξ*(∫z,c z)|≤_
  rw [integral_add hp.1 (hi.const_mul _),integral_const_mul,add_sub_cancel_right]
  nlinarith only [hbound]

end PlanarArxiv.Multicore
