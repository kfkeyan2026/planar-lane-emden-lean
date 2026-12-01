import PaperIdentificationFarSource
import PaperIdentificationCenteredCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The true regular and physically distant parts of the Green source,
after centering and a physical cutoff, obey the small-center bound needed
by the logarithmic inverse. The constant precedes the source and center. -/
theorem physical_green_error_cutoff (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a:Plane} {ρ r:ℝ} (hρ:0<ρ) (hr:0<r) (hrρ:4*r≤ρ)
    (hball:closedBall a (4*ρ)⊆D.region) :
    ∃C>0,∀ξ∈ball a ρ,∀f:Plane→ℝ,ContinuousOn f (closure D.region)→
      ∀t M δ:ℝ,0≤t→0≤M→0<δ→t*(∫z in D.region,|f z|)≤M→
      ∃h:Plane→ℝ,Continuous h ∧ h 0=0 ∧ DifferentiableAt ℝ h 0 ∧
        (∀y,‖y‖≤2*r/δ→h y=t*(bridgePotential (farTranslatedSource D.region ξ r f) (δ • y)-
          (regularSourceIntegral D hg f (ξ+δ • y)-regularSourceIntegral D hg f ξ))) ∧
        (∀y,|h y|≤C*M*min (δ*‖y‖) 1) ∧ ‖fderiv ℝ h 0‖≤C*M*δ := by
  obtain ⟨G,hG,hReg⟩ := regular_source_integral_C1_bound D hg hρ hball
  let J := 1/(2*Real.pi*r)
  have hJ : 0<J := by dsimp [J]; positivity
  let C := (G+J)*(1+3*r)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ξ hξ f hf t M δ ht hM hδ hbudget
  let g := farTranslatedSource D.region ξ r f
  let Ψ := regularSourceIntegral D hg f
  let I := ∫z in D.region,|f z|
  have hI : 0≤I := integral_nonneg (fun z=>abs_nonneg (f z))
  have hfi : IntegrableOn f D.region := (hf.integrableOn_compact D.compact).mono_set subset_closure
  obtain ⟨hgm,hgi,⟨Mg,hMg,hgb⟩,hgw⟩ := farTranslatedSource_regular D ξ r hf
  have hmass : (∫z,|g z|)≤I := (farTranslatedSource_integral_mass D.isOpen.measurableSet ξ r hfi).2
  have hfar := far_source_centered_potential_C1 hgm hgi hMg (Eventually.of_forall hgb) hgw hr
    (fun z hz=>farTranslatedSource_zero _ _ _ _ hz)
  have hreg := hReg f hfi
  have hξ2 : ξ∈ball a (2*ρ) := ball_subset_ball (by linarith : ρ≤2*ρ) hξ
  have hξ3 : ξ∈closedBall a (3*ρ) := ball_subset_closedBall
    (ball_subset_ball (by linarith : ρ≤3*ρ) hξ)
  have hinside (x:Plane) (hx:x∈closedBall (0:Plane) (3*r)) : ξ+x∈ball a (2*ρ) := by
    have hxt : ‖x‖≤3*r := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hξt := mem_ball.mp hξ
    have hh := dist_triangle (ξ+x) ξ a
    simp only [dist_eq_norm,add_sub_cancel_left] at hh
    exact mem_ball.mpr (by rw [dist_eq_norm] at hξt ⊢; linarith)
  have hinside3 (x:Plane) (hx:x∈closedBall (0:Plane) (3*r)) : ξ+x∈closedBall a (3*ρ) :=
    ball_subset_closedBall (ball_subset_ball (by linarith : 2*ρ≤3*ρ) (hinside x hx))
  let F : Plane→ℝ := fun x=>t*(bridgePotential g x-(Ψ (ξ+x)-Ψ ξ))
  have hFc : ContinuousOn F (ball 0 (3*r)) := by
    intro x hx
    have hfD := (hfar.1 x (ball_subset_closedBall hx)).1
    have hrD := (hreg.2.1 (ξ+x) (hinside x (ball_subset_closedBall hx))).1
    exact (hfD.continuousAt.sub ((hrD.continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).sub continuousAt_const)).const_mul t |>.continuousWithinAt
  have h0 : F 0=0 := by simp [F,Ψ,bridgePotential_zero]
  have hzero : (0:Plane)∈closedBall (0:Plane) (3*r) := mem_closedBall_self (by positivity)
  have hshift : HasFDerivAt (fun x:Plane=>Ψ (ξ+x)-Ψ ξ) (fderiv ℝ Ψ ξ) 0 := by
    have hbase : HasFDerivAt Ψ (fderiv ℝ Ψ ξ) (ξ+(0:Plane)) := by
      simpa only [add_zero] using (hreg.2.1 ξ hξ2).1.hasFDerivAt
    have hmap : HasFDerivAt (fun x:Plane=>ξ+x) (ContinuousLinearMap.id ℝ Plane) 0 := by
      exact (hasFDerivAt_id (𝕜:=ℝ) (0:Plane)).const_add ξ
    simpa only [Function.comp_apply,ContinuousLinearMap.comp_id] using (hbase.comp (0:Plane) hmap).sub_const (Ψ ξ)
  have hFD : HasFDerivAt F (t • (fderiv ℝ (bridgePotential g) 0-fderiv ℝ Ψ ξ)) 0 :=
    ((hfar.1 0 hzero).1.hasFDerivAt.sub hshift).const_mul t
  have hFd : ‖fderiv ℝ F 0‖≤(G+J)*M := by
    rw [hFD.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    have hf0 : ‖fderiv ℝ (bridgePotential g) 0‖≤J*I :=
      (hfar.1 0 hzero).2.trans (mul_le_mul_of_nonneg_left hmass hJ.le)
    have hr0 : ‖fderiv ℝ Ψ ξ‖≤G*I := (hreg.2.1 ξ hξ2).2
    calc
      _ ≤ t*(‖fderiv ℝ (bridgePotential g) 0‖+‖fderiv ℝ Ψ ξ‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht
      _ ≤ t*(J*I+G*I) := mul_le_mul_of_nonneg_left (add_le_add hf0 hr0) ht
      _ ≤ (G+J)*M := by nlinarith [mul_le_mul_of_nonneg_left hbudget (by positivity : 0≤G+J)]
  have hFb : ∀x∈closedBall (0:Plane) (3*r),|F x|≤((G+J)*M)*‖x‖ := by
    intro x hx
    have hf0 := hfar.2 x hx 0 hzero
    simp only [bridgePotential_zero,sub_zero] at hf0
    have hr0 := hreg.2.2 (ξ+x) (hinside3 x hx) ξ hξ3
    rw [add_sub_cancel_left] at hr0
    have hfm : J*(∫z,|g z|)≤J*I := mul_le_mul_of_nonneg_left hmass hJ.le
    have hsum : |bridgePotential g x-(Ψ (ξ+x)-Ψ ξ)|≤(J+G)*I*‖x‖ :=
      (abs_sub _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hfm (norm_nonneg x)])
    change |t*(bridgePotential g x-(Ψ (ξ+x)-Ψ ξ))|≤_
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hsum ht).trans (by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget
        (show 0≤G+J by positivity)) (norm_nonneg x)
      nlinarith only [hh])
  obtain ⟨h,hc,hz,hd,he,hb,hder⟩ := centered_physical_cutoff hr hδ (by positivity : 0≤(G+J)*M)
    hFc hFD.differentiableAt h0 hFd hFb
  refine ⟨h,hc,hz,hd,he,?_,?_⟩
  · intro y
    exact (hb y).trans_eq (by dsimp [C]; ring)
  · exact hder.trans (by dsimp [C]; nlinarith [mul_nonneg (by positivity : 0≤3*r) (by positivity : 0≤(G+J)*M*δ)])

end PlanarArxiv.Multicore
