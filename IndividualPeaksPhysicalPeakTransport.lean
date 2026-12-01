import IndividualPeaksActualInnerPeaks
import IndividualPeaksPhysicalRescaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The physical critical point, strict local maximum and nondegenerate
ordinary Hessian are transported by the actual affine rescaling. -/
theorem physical_peak_of_inner_peak (U:Plane→ℝ) (ξ y:Plane) {δ q A r:ℝ}
    (hδ:0<δ) (hq:0<q) (hA:0<A)
    (hpeak:InnerCriticalPeak (fun z=>q*(U (ξ+δ•z)/A-1)) r y) :
    let x:=ξ+δ•y
    fderiv ℝ U x=0 ∧ IsLocalMax U x ∧
      (∀ᶠz in 𝓝[≠] x,U z<U x) ∧
      Function.Injective (fderiv ℝ (fderiv ℝ U) x) ∧ U ξ≤U x ∧
      (∀z,‖z-ξ‖≤δ*r→fderiv ℝ U z=0→z=x) := by
  intro x
  let f:=fun z:Plane=>q*(U (ξ+δ•z)/A-1)
  let T:=fun z:Plane=>δ⁻¹•(z-ξ)
  have hT (z:Plane):ξ+δ•T z=z:=by
    simp only [T,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  have hTy:T x=y:=by
    simp only [T,x,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  have hct:Continuous T:=by dsimp [T]; fun_prop
  have hbound:T ⁻¹' closedBall (0:Plane) r∈𝓝 x:=by
    apply hct.continuousAt.preimage_mem_nhds
    rw [hTy]
    exact mem_of_superset (isOpen_ball.mem_nhds hpeak.mem_ball) ball_subset_closedBall
  have hval (z:Plane):f (T z)=q*(U z/A-1):=by dsimp [f]; rw [hT]
  have hfy:f y=q*(U x/A-1):=rfl
  have hle (z:Plane) (hz:T z∈closedBall (0:Plane) r):U z≤U x:=by
    have hh:=hpeak.maximal hz
    change f (T z)≤f y at hh
    rw [hval,hfy] at hh
    have hdiv:U z/A≤U x/A:=by nlinarith
    exact (div_le_div_iff_of_pos_right hA).mp hdiv
  have hloc:IsLocalMax U x:=by
    filter_upwards [hbound] with z hz
    exact hle z hz
  have hstrict:∀ᶠz in 𝓝[≠] x,U z<U x:=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hbound,self_mem_nhdsWithin] with z hz hzx
    have hne:T z≠y:=by
      intro he
      have hh:=hT z
      rw [he] at hh
      exact hzx hh.symm
    have hh:=hpeak.strict (T z) hz hne
    change f (T z)<f y at hh
    rw [hval,hfy] at hh
    have hdiv:U z/A<U x/A:=by nlinarith
    exact (div_lt_div_iff_of_pos_right hA).mp hdiv
  have hd:=normalized_physical_derivatives U ξ y hδ hq hA
  refine ⟨hd.2.2.mp hpeak.critical,hloc,hstrict,?_,?_,?_⟩
  · intro v w hvw
    apply hpeak.nondegenerate
    rw [hd.2.1]
    change (q*δ^2/A) • (fderiv ℝ (fderiv ℝ U) x) v =
      (q*δ^2/A) • (fderiv ℝ (fderiv ℝ U) x) w
    rw [hvw]
  · have hh:=hpeak.center_le
    change q*(U (ξ+δ•(0:Plane))/A-1)≤q*(U x/A-1) at hh
    simp only [smul_zero,add_zero] at hh
    have hdiv:U ξ/A≤U x/A:=by nlinarith
    exact (div_le_div_iff_of_pos_right hA).mp hdiv
  · intro z hz hzc
    have hn:‖T z‖=‖z-ξ‖/δ:=by
      simp only [T,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
      ring
    have hmem:T z∈closedBall (0:Plane) r:=by
      rw [mem_closedBall,dist_zero_right,hn]
      exact (div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using hz)
    have hdc:=normalized_physical_derivatives U ξ (T z) hδ hq hA
    rw [hT] at hdc
    have he:T z=y:=hpeak.unique (T z) hmem (hdc.2.2.mpr hzc)
    have hh:=hT z
    rw [he] at hh
    exact hh.symm

end RadialPower.IndividualPeaks
