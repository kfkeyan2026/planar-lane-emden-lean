import PaperIdentificationCoreSource
import PaperIdentificationPowerPotential
import PaperIdentificationIntegralExtension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower RadialShooting
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual local pair and the finite radial IVP determine a whole-
plane logarithmic system. Integrability, continuous extension, growth and
the central derivative are proved from the real source envelopes. -/
theorem finite_radial_core_integral_system {p q s m R S A B H:ℝ}
    (sol:PowerSolution p q s) (hp:1<p) (hq:1<q) (hm:2 < m)
    (hR:0<R) (hRS:R≤S) (hA:0≤A) (hB:0≤B)
    (U V h₁ h₂:Plane→ℝ)
    (hUc:ContinuousOn U (closedBall 0 S)) (hVc:ContinuousOn V (closedBall 0 S))
    (hU0:U 0=s) (hV0:V 0=0) (hVd:HasFDerivAt V (0:Plane→L[ℝ]ℝ) 0)
    (hh₁:Continuous h₁) (hh₂:Continuous h₂)
    (hhb:∀y,|h₁ y|≤H*ell y ∧ |h₂ y|≤H*ell y)
    (hactual:∀z∈ball (0:Plane) S,
      powerSource p (V z)+powerSource q (U z)≤A*(1+‖z‖)^(-m))
    (hradial:∀r≥0,powerSource p (sol.v r)+powerSource q (sol.u r)≤B*(1+r)^(-m))
    (heU:∀y∈ball (0:Plane) R,U y-s=
      bridgePotential ((ball (0:Plane) S).indicator (fun z=>powerSource p (V z))) y+h₁ y)
    (heV:∀y∈ball (0:Plane) R,V y=
      bridgePotential ((ball (0:Plane) S).indicator (fun z=>powerSource q (U z))) y+h₂ y) :
    let c₁:=truncatedMeanSlope p R (fun z=>sol.v ‖z‖) V
    let c₂:=truncatedMeanSlope q R (fun z=>sol.u ‖z‖) U
    let τ₁:=annularTailDifference R S (fun z=>powerSource p (V z)) (fun z=>powerSource p (sol.v ‖z‖))
    let τ₂:=annularTailDifference R S (fun z=>powerSource q (U z)) (fun z=>powerSource q (sol.u ‖z‖))
    ∃w₁ w₂:Plane→ℝ,
      EqOn w₁ (fun z=>U z-sol.u ‖z‖) (ball 0 R) ∧
      EqOn w₂ (fun z=>V z-sol.v ‖z‖) (ball 0 R) ∧
      InLogPairSpace w₁ w₂ ∧ w₁ 0=0 ∧ w₂ 0=0 ∧ HasFDerivAt w₂ (0:Plane→L[ℝ]ℝ) 0 ∧
      (∀y,w₁ y=bridgePotential (fun z=>c₁ z*w₂ z) y+h₁ y+bridgePotential τ₁ y) ∧
      (∀y,w₂ y=bridgePotential (fun z=>c₂ z*w₁ z) y+h₂ y+bridgePotential τ₂ y) := by
  let a:=fun z:Plane=>U z-sol.u ‖z‖
  let b:=fun z:Plane=>V z-sol.v ‖z‖
  let c₁:=truncatedMeanSlope p R (fun z=>sol.v ‖z‖) V
  let c₂:=truncatedMeanSlope q R (fun z=>sol.u ‖z‖) U
  let f₁:=fun z:Plane=>powerSource p (V z)
  let f₂:=fun z:Plane=>powerSource q (U z)
  let g₁:=fun z:Plane=>powerSource p (sol.v ‖z‖)
  let g₂:=fun z:Plane=>powerSource q (sol.u ‖z‖)
  let τ₁:=annularTailDifference R S f₁ g₁
  let τ₂:=annularTailDifference R S f₂ g₂
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hf₁:∀z∈ball (0:Plane) S,|f₁ z|≤A*(1+‖z‖)^(-m) := by
    intro z hz
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact (le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hactual z hz)
  have hf₂:∀z∈ball (0:Plane) S,|f₂ z|≤A*(1+‖z‖)^(-m) := by
    intro z hz
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact (le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hactual z hz)
  have hg₁:∀z,|g₁ z|≤B*(1+‖z‖)^(-m) := by
    intro z
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact (le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hradial ‖z‖ (norm_nonneg z))
  have hg₂:∀z,|g₂ z|≤B*(1+‖z‖)^(-m) := by
    intro z
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact (le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hradial ‖z‖ (norm_nonneg z))
  have hruc:Continuous (fun z:Plane=>sol.u ‖z‖):=
    continuousOn_univ.mp (sol.equation_u.continuous.comp continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  have hrvc:Continuous (fun z:Plane=>sol.v ‖z‖):=
    continuousOn_univ.mp (sol.equation_v.continuous.comp continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  have hg₁m:AEStronglyMeasurable g₁ volume:=((powerSource_continuous hp0).comp hrvc).aestronglyMeasurable
  have hg₂m:AEStronglyMeasurable g₂ volume:=((powerSource_continuous hq0).comp hruc).aestronglyMeasurable
  have hf₁m:AEStronglyMeasurable f₁ (volume.restrict (ball (0:Plane) S)):=
    (((powerSource_continuous hp0).comp_continuousOn hVc).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hf₂m:AEStronglyMeasurable f₂ (volume.restrict (ball (0:Plane) S)):=
    (((powerSource_continuous hq0).comp_continuousOn hUc).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hτ₁m:=annularTailDifference_aestronglyMeasurable (R:=R) hf₁m hg₁m
  have hτ₂m:=annularTailDifference_aestronglyMeasurable (R:=R) hf₂m hg₂m
  have hτ₁b:=annularTailDifference_envelope (R:=R) hA hB hf₁ hg₁
  have hτ₂b:=annularTailDifference_envelope (R:=R) hA hB hf₂ hg₂
  have hτ₁r:=decaying_source_potential_regular hm (add_nonneg hA hB) hτ₁m (Eventually.of_forall hτ₁b)
  have hτ₂r:=decaying_source_potential_regular hm (add_nonneg hA hB) hτ₂m (Eventually.of_forall hτ₂b)
  have hf₁r:=truncated_power_source_regular hp0 hm hA V hVc hf₁
  have hf₂r:=truncated_power_source_regular hq0 hm hA U hUc hf₂
  have hg₁r:=decaying_source_potential_regular hm hB hg₁m (Eventually.of_forall hg₁)
  have hg₂r:=decaying_source_potential_regular hm hB hg₂m (Eventually.of_forall hg₂)
  have hc₁r:=core_difference_source_regular hp hRS hm hA hB V (fun z=>sol.v ‖z‖) hVc hrvc hf₁ hg₁
  have hc₂r:=core_difference_source_regular hq hRS hm hA hB U (fun z=>sol.u ‖z‖) hUc hruc hf₂ hg₂
  have hrad:=finite_radial_centered_potential sol hp hq hm hB hradial
  have ha:∀y∈ball (0:Plane) R,a y=bridgePotential (fun z=>c₁ z*b z) y+h₁ y+bridgePotential τ₁ y := by
    intro y hy
    exact core_difference_integral_identity hp hRS V (fun z=>sol.v ‖z‖) U
      (fun z=>sol.u ‖z‖) h₁ s y (heU y hy) (hrad.1 y)
      (hf₁r.2.2.2.2 y) (hg₁r.2.2 y) (hc₁r.2.2.2.2 y) (hτ₁r.2.2 y)
  have hb:∀y∈ball (0:Plane) R,b y=bridgePotential (fun z=>c₂ z*a z) y+h₂ y+bridgePotential τ₂ y := by
    intro y hy
    exact core_difference_integral_identity hq hRS U (fun z=>sol.u ‖z‖) V
      (fun z=>sol.v ‖z‖) h₂ 0 y (by simpa only [sub_zero] using heV y hy)
      (by simpa only [sub_zero] using hrad.2 y)
      (hf₂r.2.2.2.2 y) (hg₂r.2.2 y) (hc₂r.2.2.2.2 y) (hτ₂r.2.2 y)
  obtain ⟨w₁,w₂,hew₁,hew₂,he₁,he₂,hex₁,hex₂⟩:=core_integral_extension (ball 0 R)
    c₁ c₂ a b h₁ h₂ τ₁ τ₂
    (fun z hz=>indicator_of_notMem hz _) (fun z hz=>indicator_of_notMem hz _) ha hb
  have hw₁:Continuous w₁ := by
    have he:w₁=fun y=>bridgePotential (fun z=>c₁ z*b z) y+h₁ y+bridgePotential τ₁ y:=funext hex₁
    rw [he]
    exact (hc₁r.2.2.1.add hh₁).add hτ₁r.1
  have hw₂:Continuous w₂ := by
    have he:w₂=fun y=>bridgePotential (fun z=>c₂ z*a z) y+h₂ y+bridgePotential τ₂ y:=funext hex₂
    rw [he]
    exact (hc₂r.2.2.1.add hh₂).add hτ₂r.1
  obtain ⟨K,hK,hbound⟩:=power_envelope_potential_bound hm
  have hb₁:=(hbound (A+B) _ (add_nonneg hA hB) hc₁r.1 (Eventually.of_forall hc₁r.2.1)).2.2.2.1
  have hb₂:=(hbound (A+B) _ (add_nonneg hA hB) hc₂r.1 (Eventually.of_forall hc₂r.2.1)).2.2.2.1
  have ht₁:=(hbound (A+B) _ (add_nonneg hA hB) hτ₁m (Eventually.of_forall hτ₁b)).2.2.2.1
  have ht₂:=(hbound (A+B) _ (add_nonneg hA hB) hτ₂m (Eventually.of_forall hτ₂b)).2.2.2.1
  have hwb:∀y,|w₁ y|+|w₂ y|≤(4*K*(A+B)+2*H)*ell y := by
    intro y
    rw [hex₁ y,hex₂ y]
    have h1:|bridgePotential (fun z=>c₁ z*b z) y+h₁ y+bridgePotential τ₁ y|≤
      |bridgePotential (fun z=>c₁ z*b z) y|+|h₁ y|+|bridgePotential τ₁ y|:=abs_add_three _ _ _
    have h2:|bridgePotential (fun z=>c₂ z*a z) y+h₂ y+bridgePotential τ₂ y|≤
      |bridgePotential (fun z=>c₂ z*a z) y|+|h₂ y|+|bridgePotential τ₂ y|:=abs_add_three _ _ _
    nlinarith [hb₁ y,hb₂ y,ht₁ y,ht₂ y,(hhb y).1,(hhb y).2]
  have hz:(0:Plane)∈ball (0:Plane) R:=mem_ball_self hR
  have hw₁0:w₁ 0=0:=by rw [hew₁ hz]; simp [a,hU0,sol.initial_u]
  have hw₂0:w₂ 0=0:=by rw [hew₂ hz]; simp [b,hV0,sol.initial_v]
  have hrder:HasFDerivAt (fun z:Plane=>sol.v ‖z‖) (0:Plane→L[ℝ]ℝ) 0:=radial_hasFDerivAt_zero (by
    simpa only [sol.initial_dv] using sol.equation_v.derivative 0 le_rfl)
  have hbd:HasFDerivAt b (0:Plane→L[ℝ]ℝ) 0:=by
    convert! hVd.sub hrder using 1
    simp
  have hwd:HasFDerivAt w₂ (0:Plane→L[ℝ]ℝ) 0 := hbd.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:Plane) hR] with z hz
    exact hew₂ hz)
  exact ⟨w₁,w₂,hew₁,hew₂,(inLogPairSpace_of_point_bound hw₁ hw₂ hwb).1,hw₁0,hw₂0,hwd,he₁,he₂⟩

end PlanarArxiv.Multicore
