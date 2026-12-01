import LinearCoreAffineIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual physical integral is transported with its two-dimensional
Jacobian. Uniform decay and local convergence prove its integrability and
limit; neither a finite logarithmic moment nor a first moment is an input. -/
theorem physical_core_log_moment_convergence {m ρ A M:ℝ} (hm : 2 < m)
    (hρ:0<ρ) (hA:0≤A) (hM:0≤M) {δ:ℕ→ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0))
    (ξ:ℕ→E) (q w:ℕ→E→ℝ) (Q W:E→ℝ)
    (hqc:∀n,ContinuousOn (q n) (ball (ξ n) ρ))
    (hwc:∀n,ContinuousOn (w n) (ball (ξ n) ρ))
    (hqb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),
      |δ n^2*q n (ξ n+δ n•y)|≤A*(1+‖y‖)^(-m))
    (hwb:∀n,∀x∈ball (ξ n) ρ,|w n x|≤M)
    (hq:∀y,Tendsto (fun n=>δ n^2*q n (ξ n+δ n•y)) atTop (𝓝 (Q y)))
    (hw:∀y,Tendsto (fun n=>w n (ξ n+δ n•y)) atTop (𝓝 (W y))) :
    (∀ᶠn in atTop,IntegrableOn (fun x=>Real.log (‖x-ξ n‖/δ n)*q n x*w n x) (ball (ξ n) ρ)) ∧
    Integrable (fun y=>Real.log ‖y‖*Q y*W y) ∧
    Tendsto (fun n=>∫x in ball (ξ n) ρ,Real.log (‖x-ξ n‖/δ n)*q n x*w n x) atTop
      (𝓝 (∫y:E,Real.log ‖y‖*Q y*W y)) := by
  let qr:ℕ→E→ℝ:=fun n y=>δ n^2*q n (ξ n+δ n•y)
  let wr:ℕ→E→ℝ:=fun n y=>w n (ξ n+δ n•y)
  have hmap (n:ℕ):MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 (ρ/δ n)) (ball (ξ n) ρ) :=
    fun y hy=>(affine_core_mem_iff (hd n) (ξ n) y ρ).mpr hy
  have hcont (n:ℕ):Continuous (fun y:E=>ξ n+δ n•y) :=
    continuous_const.add (continuous_id.const_smul (δ n))
  have hqc' (n:ℕ):ContinuousOn (qr n) (ball 0 (ρ/δ n)) := by
    exact ((hqc n).comp (hcont n).continuousOn (hmap n)).const_mul ((δ n)^2)
  have hwc' (n:ℕ):ContinuousOn (wr n) (ball 0 (ρ/δ n)) := by
    exact (hwc n).comp (hcont n).continuousOn (hmap n)
  have hwb':∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|wr n y|≤M :=
    Eventually.of_forall (fun n y hy=>hwb n _ (hmap n hy))
  have hQm:AEStronglyMeasurable Q := growing_core_limit_measurable hd hδ hρ
    (fun n=>(hqc' n).aestronglyMeasurable measurableSet_ball) hq
  have hWm:AEStronglyMeasurable W := growing_core_limit_measurable hd hδ hρ
    (fun n=>(hwc' n).aestronglyMeasurable measurableSet_ball) hw
  obtain ⟨hi,hlI,ht⟩:=growing_core_log_moment_convergence hm hρ hA hM hd hδ qr wr Q W
    (Eventually.of_forall (fun n=>(hqc' n).aestronglyMeasurable measurableSet_ball))
    (Eventually.of_forall (fun n=>(hwc' n).aestronglyMeasurable measurableSet_ball))
    hqb hwb' hq hw hQm hWm
  refine ⟨?_,hlI,?_⟩
  · filter_upwards [hi] with n hn
    apply (plane_core_integrable_affine_iff _ (hd n) (ξ n) ρ).mpr
    apply (hn.const_mul ((δ n)^2)⁻¹).congr
    filter_upwards [] with y
    dsimp [qr,wr]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hd n),
      mul_div_cancel_left₀ _ (hd n).ne']
    field_simp [(hd n).ne']
  · have he:(fun n=>∫x in ball (ξ n) ρ,Real.log (‖x-ξ n‖/δ n)*q n x*w n x)=
        (fun n=>∫y in ball (0:E) (ρ/δ n),Real.log ‖y‖*qr n y*wr n y) :=
      funext (fun n=>core_log_moment_affine (q n) (w n) (hd n) (ξ n) ρ)
    rw [he]
    exact ht

end RadialPower.ProjectedLinear
