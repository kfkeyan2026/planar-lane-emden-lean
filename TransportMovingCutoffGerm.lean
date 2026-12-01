import TransportActualCutoffParameterJets

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.Transport
open ProjectionSpatial
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Away from the original pole, the moving cutoff equals the literal
physical tail on a space neighborhood, uniformly for small parameters. -/
theorem selectedMovingCutoff_eventuallyEq
    (b : Bool) (p κ s d η : ℝ) (hd : 0<d) (hη : 0<η)
    (L σ : ℝ→ℝ) (ξ : ℝ→Plane)
    (hL : ContinuousAt L 0) (hσ : ContinuousAt σ 0) (hξ : ContinuousAt ξ 0)
    (hs0 : σ 0=s) (hA0 : selectedTailAmplitude b p κ (L 0)≠0)
    (x : Plane) (hx : d≤‖x-ξ 0‖) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      selectedMovingCutoff b p κ s d η hd L σ ξ t =ᶠ[𝓝 x]
        (fun y => selectedTailAmplitude b p κ (L t)*
          selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖y-ξ t‖)) := by
  have he : ContinuousAt (fun t => Real.exp (L t-L 0)) 0 :=
    Real.continuous_exp.continuousAt.comp (hL.sub continuousAt_const)
  have hevent : ∀ᶠ t in 𝓝 (0:ℝ),(3/4:ℝ)<Real.exp (L t-L 0) := by
    apply he.eventually (Ioi_mem_nhds _)
    simp only [sub_self,Real.exp_zero]
    norm_num
  have hc : ContinuousAt (fun t => ‖ξ t-ξ 0‖) 0 := (hξ.sub continuousAt_const).norm
  have hcevent : ∀ᶠ t in 𝓝 (0:ℝ),‖ξ t-ξ 0‖<d/8 := by
    apply hc.eventually (Iio_mem_nhds _)
    simpa only [sub_self,norm_zero] using (show (0:ℝ)<d/8 by positivity)
  have hs : ContinuousAt (fun t => ‖σ t-s‖) 0 := (hσ.sub continuousAt_const).norm
  have hsevent : ∀ᶠ t in 𝓝 (0:ℝ),|σ t-s|≤η := by
    have hh := hs.eventually (Iio_mem_nhds (show ‖σ 0-s‖<η by simpa only [hs0,sub_self,norm_zero] using hη))
    filter_upwards [hh] with t ht
    simpa only [Real.norm_eq_abs] using ht.le
  filter_upwards [hevent,hcevent,hsevent] with t het hct hst
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ)<d/8 by positivity)] with y hy
  have hyx : ‖y-x‖<d/8 := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
  have hn : 3*d/4≤‖y-ξ t‖ := by
    have ht : ‖x-ξ 0‖≤‖y-x‖+‖y-ξ t‖+‖ξ t-ξ 0‖ := by
      calc
        ‖x-ξ 0‖ = ‖-(y-x)+(y-ξ t)+(ξ t-ξ 0)‖ := by congr 1; abel
        _ ≤ ‖-(y-x)+(y-ξ t)‖+‖ξ t-ξ 0‖ := norm_add_le _ _
        _ ≤ (‖-(y-x)‖+‖y-ξ t‖)+‖ξ t-ξ 0‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by rw [norm_neg]
    linarith
  have hdisp : (tailAffineGeometry L ξ t).1 • y+(tailAffineGeometry L ξ t).2-ξ 0 =
      Real.exp (L t-L 0) • (y-ξ t) := by
    simp only [tailAffineGeometry,smul_sub]
    abel
  have hcut : exteriorCutoff (ξ 0) d hd
      ((tailAffineGeometry L ξ t).1 • y+(tailAffineGeometry L ξ t).2)=1 := by
    apply exteriorCutoff_eq_one hd
    rw [hdisp,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hh := mul_le_mul het.le hn (by positivity : (0:ℝ)≤3*d/4) (Real.exp_pos _).le
    nlinarith
  unfold selectedMovingCutoff cutoffInitialFamily
  rw [if_pos hst,hcut,one_mul]
  dsimp only
  rw [tailAffineGeometry_radius]
  have heq : s+(σ t-s)=σ t := by ring
  rw [heq]
  field_simp

end RadialPower.Transport
