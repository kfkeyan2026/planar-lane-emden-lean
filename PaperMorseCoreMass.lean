import LinearCoreMeasurableMoment
import ResidualIntegralKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The integrable algebraic coefficient tail controls the complete growing
core, including signed bounded tests. No limiting mass is assumed. -/
theorem growing_core_mass_convergence {m ρ A M:ℝ} (hm : 2 < m)
    (hρ:0<ρ) (hA:0≤A) (hM:0≤M) {δ:ℕ→ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0))
    (q w:ℕ→E→ℝ) (Q W:E→ℝ)
    (hqm:∀ᶠn in atTop,AEStronglyMeasurable (q n) (volume.restrict (ball 0 (ρ/δ n))))
    (hwm:∀ᶠn in atTop,AEStronglyMeasurable (w n) (volume.restrict (ball 0 (ρ/δ n))))
    (hqb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|q n y|≤A*(1+‖y‖)^(-m))
    (hwb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|w n y|≤M)
    (hq:∀y,Tendsto (fun n=>q n y) atTop (𝓝 (Q y)))
    (hw:∀y,Tendsto (fun n=>w n y) atTop (𝓝 (W y)))
    (hQm:AEStronglyMeasurable Q) (hWm:AEStronglyMeasurable W) :
    (∀ᶠn in atTop,IntegrableOn (fun y=>q n y*w n y) (ball 0 (ρ/δ n))) ∧
    Integrable (fun y=>Q y*W y) ∧
    Tendsto (fun n=>∫y in ball (0:E) (ρ/δ n),q n y*w n y) atTop
      (𝓝 (∫y:E,Q y*W y)) := by
  classical
  let B:=fun y:E=>A*M*(1+‖y‖)^(-m)
  let F:=fun n=>(ball (0:E) (ρ/δ n)).indicator (fun y=>q n y*w n y)
  have hB:Integrable B := (RadialPower.Residual.integrable_decay m hm).const_mul (A*M)
  have hBn (y:E):0≤B y := mul_nonneg (mul_nonneg hA hM) (Real.rpow_nonneg (by positivity) _)
  have hFm:∀ᶠn in atTop,AEStronglyMeasurable (F n) := by
    filter_upwards [hqm,hwm] with n hn hw'
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hn.mul hw')
  have hbound (y:E) (a b:ℝ) (ha:|a|≤A*(1+‖y‖)^(-m)) (hb:|b|≤M) :
      ‖a*b‖≤B y := by
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (A*(1+‖y‖)^(-m))*M :=
        mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hFb:∀ᶠn in atTop,∀y:E,‖F n y‖≤B y := by
    filter_upwards [hqb,hwb] with n hn hwn y
    by_cases hy:y∈ball (0:E) (ρ/δ n)
    · simpa only [F,indicator_of_mem hy] using hbound y (q n y) (w n y) (hn y hy) (hwn y hy)
    · simpa only [F,indicator_of_notMem hy,norm_zero] using hBn y
  have hFl:∀y:E,Tendsto (fun n=>F n y) atTop (𝓝 (Q y*W y)) := by
    intro y
    apply ((hq y).mul (hw y)).congr'
    filter_upwards [growing_core_eventually_contains hd hδ hρ y] with n hn
    simp only [F,indicator_of_mem hn]
  have hlimb (y:E):‖Q y*W y‖≤B y := by
    exact le_of_tendsto (hFl y).norm (hFb.mono (fun _ hn=>hn y))
  have hlimI:Integrable (fun y=>Q y*W y) :=
    hB.mono' (hQm.mul hWm) (ae_of_all _ hlimb)
  refine ⟨?_,hlimI,?_⟩
  · filter_upwards [hFm,hFb] with n hn hbn
    exact (integrable_indicator_iff measurableSet_ball).mp (hB.mono' hn (ae_of_all _ hbn))
  · have ht:Tendsto (fun n=>∫y:E,F n y) atTop (𝓝 (∫y:E,Q y*W y)) :=
      tendsto_integral_filter_of_dominated_convergence B hFm
        (hFb.mono (fun _ hn=>ae_of_all _ hn)) hB (ae_of_all _ hFl)
    simpa only [F,integral_indicator measurableSet_ball] using ht


/-- The actual two-dimensional affine Jacobian transports the complete mass. -/
theorem physical_core_mass_convergence {m ρ A M:ℝ} (hm : 2 < m)
    (hρ:0<ρ) (hA:0≤A) (hM:0≤M) {δ:ℕ→ℝ}
    (hd:∀n,0<δ n) (hδ:Tendsto δ atTop (𝓝 0))
    (ξ:ℕ→E) (q w:ℕ→E→ℝ) (Q W:E→ℝ)
    (hqc:∀n,ContinuousOn (q n) (ball (ξ n) ρ))
    (hwm:∀n,AEStronglyMeasurable (w n) (volume.restrict (ball (ξ n) ρ)))
    (hqb:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),
      |δ n^2*q n (ξ n+δ n•y)|≤A*(1+‖y‖)^(-m))
    (hwb:∀n,∀x∈ball (ξ n) ρ,|w n x|≤M)
    (hq:∀y,Tendsto (fun n=>δ n^2*q n (ξ n+δ n•y)) atTop (𝓝 (Q y)))
    (hw:∀y,Tendsto (fun n=>w n (ξ n+δ n•y)) atTop (𝓝 (W y))) :
    (∀ᶠn in atTop,IntegrableOn (fun x=>q n x*w n x) (ball (ξ n) ρ)) ∧
    Integrable (fun y=>Q y*W y) ∧
    Tendsto (fun n=>∫x in ball (ξ n) ρ,q n x*w n x) atTop
      (𝓝 (∫y:E,Q y*W y)) := by
  let qr:ℕ→E→ℝ:=fun n y=>δ n^2*q n (ξ n+δ n•y)
  let wr:ℕ→E→ℝ:=fun n y=>w n (ξ n+δ n•y)
  have hmap (n:ℕ):MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 (ρ/δ n)) (ball (ξ n) ρ) :=
    fun y hy=>(affine_core_mem_iff (hd n) (ξ n) y ρ).mpr hy
  have hcont (n:ℕ):Continuous (fun y:E=>ξ n+δ n•y) :=
    continuous_const.add (continuous_id.const_smul (δ n))
  have hqc' (n:ℕ):ContinuousOn (qr n) (ball 0 (ρ/δ n)) := by
    exact ((hqc n).comp (hcont n).continuousOn (hmap n)).const_mul ((δ n)^2)
  have hwm' (n:ℕ):AEStronglyMeasurable (wr n) (volume.restrict (ball 0 (ρ/δ n))) :=
    core_aestronglyMeasurable_affine (hd n) (ξ n) ρ (hwm n)
  have hwb':∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),|wr n y|≤M :=
    Eventually.of_forall (fun n y hy=>hwb n _ (hmap n hy))
  have hQm:AEStronglyMeasurable Q := growing_core_limit_measurable hd hδ hρ
    (fun n=>(hqc' n).aestronglyMeasurable measurableSet_ball) hq
  have hWm:AEStronglyMeasurable W := growing_core_limit_measurable hd hδ hρ
    hwm' hw
  obtain ⟨hi,hlI,ht⟩:=growing_core_mass_convergence hm hρ hA hM hd hδ qr wr Q W
    (Eventually.of_forall (fun n=>(hqc' n).aestronglyMeasurable measurableSet_ball))
    (Eventually.of_forall hwm')
    hqb hwb' hq hw hQm hWm
  refine ⟨?_,hlI,?_⟩
  · filter_upwards [hi] with n hn
    apply (plane_core_integrable_affine_iff _ (hd n) (ξ n) ρ).mpr
    apply (hn.const_mul ((δ n)^2)⁻¹).congr
    filter_upwards [] with y
    dsimp [qr,wr]
    field_simp [(hd n).ne']
  · have he:(fun n=>∫x in ball (ξ n) ρ,q n x*w n x)=
        (fun n=>∫y in ball (0:E) (ρ/δ n),qr n y*wr n y) := by
      funext n
      rw [plane_core_integral_affine _ (hd n) (ξ n) ρ,←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by dsimp only [qr,wr]; ring)
    rw [he]
    exact ht

end PlanarArxiv.GroundStateEnergy
