import PaperActualCircleBounds
import ReducedCircleGradientAddition
import ReducedCircleStability
import ReducedVectorPohozaev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem vector_circle_mem_sphere {a : E} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    a+r • circleNormal θ ∈ sphere a r := by
  rw [← physicalCircle_eq_circle,mem_sphere,dist_eq_norm,physicalCircle_radius a hr]

/-- Uniform convergence of the genuine first derivatives on a fixed circle
passes the bilinear stress flux to the genuine limiting fields. -/
theorem circleStressFlux_tendsto_of_uniform_derivative
    {a : E} {r : ℝ} (hr : 0 < r) (u v : ℕ → E → ℝ) (U V : E → ℝ)
    (hu : ∀ n x, x ∈ sphere a r → ContDiffAt ℝ 1 (u n) x)
    (hv : ∀ n x, x ∈ sphere a r → ContDiffAt ℝ 1 (v n) x)
    (hU : ∀ x ∈ sphere a r, ContDiffAt ℝ 1 U x)
    (hV : ∀ x ∈ sphere a r, ContDiffAt ℝ 1 V x)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ sphere a r,
      ‖fderiv ℝ (fun y => u n y-U y) x‖ < ε ∧
      ‖fderiv ℝ (fun y => v n y-V y) x‖ < ε) :
    Tendsto (fun n => circleStressFlux a r (DeGiorgi.smoothGradField (u n))
      (DeGiorgi.smoothGradField (v n))) atTop
      (𝓝 (circleStressFlux a r (DeGiorgi.smoothGradField U) (DeGiorgi.smoothGradField V))) := by
  have hc : Continuous (fun θ : ℝ => a+r • circleNormal θ) :=
    continuous_const.add (circleNormal_continuous.const_smul r)
  have huc n := smoothGradField_continuousAlong hc
    (fun θ => hu n _ (vector_circle_mem_sphere hr.le θ))
  have hvc n := smoothGradField_continuousAlong hc
    (fun θ => hv n _ (vector_circle_mem_sphere hr.le θ))
  have hUc := smoothGradField_continuousAlong hc
    (fun θ => hU _ (vector_circle_mem_sphere hr.le θ))
  have hVc := smoothGradField_continuousAlong hc
    (fun θ => hV _ (vector_circle_mem_sphere hr.le θ))
  obtain ⟨A,hA⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn
    (show ContinuousOn (DeGiorgi.smoothGradField U) (sphere a r) from
      fun x hx => (smoothGradField_continuousAt_of_contDiffAt (hU x hx)).continuousWithinAt)
  obtain ⟨B,hB⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn
    (show ContinuousOn (DeGiorgi.smoothGradField V) (sphere a r) from
      fun x hx => (smoothGradField_continuousAt_of_contDiffAt (hV x hx)).continuousWithinAt)
  let M := |A|+|B|+2
  have hM : 0 < M := by dsimp [M]; positivity
  let C := 12*Real.pi*r*M
  have hC : 0 < C := by dsimp [C]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min 1 (ε/(C+1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  filter_upwards [hd δ hδ] with n hn
  have herr (x : E) (hx : x ∈ sphere a r) :
      ‖DeGiorgi.smoothGradField (u n) x-DeGiorgi.smoothGradField U x‖ ≤ δ ∧
      ‖DeGiorgi.smoothGradField (v n) x-DeGiorgi.smoothGradField V x‖ ≤ δ := by
    rw [smoothGradField_sub_norm_eq_fderiv,smoothGradField_sub_norm_eq_fderiv]
    have heU := fderiv_sub ((hu n x hx).differentiableAt one_ne_zero)
      ((hU x hx).differentiableAt one_ne_zero)
    have heV := fderiv_sub ((hv n x hx).differentiableAt one_ne_zero)
      ((hV x hx).differentiableAt one_ne_zero)
    exact ⟨(heU ▸ (hn x hx).1).le,(heV ▸ (hn x hx).2).le⟩
  have hb θ : ‖DeGiorgi.smoothGradField (v n) (a+r • circleNormal θ)‖ ≤ M := by
    have hx := vector_circle_mem_sphere (a := a) hr.le θ
    have ht := norm_le_norm_sub_add (DeGiorgi.smoothGradField (v n) (a+r • circleNormal θ))
      (DeGiorgi.smoothGradField V (a+r • circleNormal θ))
    have he := (herr _ hx).2
    have hd1 : δ ≤ 1 := min_le_left _ _
    have hb := hB _ hx
    dsimp [M]
    linarith [le_abs_self B,abs_nonneg A]
  have ha θ : ‖DeGiorgi.smoothGradField U (a+r • circleNormal θ)‖ ≤ M := by
    have hb := hA _ (vector_circle_mem_sphere hr.le θ)
    dsimp [M]
    linarith [le_abs_self A,abs_nonneg B]
  have hs := circleStressFlux_difference_le hr.le hM.le hδ.le
    (huc n) (hvc n) hUc hVc
    (fun θ => (herr _ (vector_circle_mem_sphere hr.le θ)).1)
    (fun θ => (herr _ (vector_circle_mem_sphere hr.le θ)).2) hb ha
  rw [dist_eq_norm]
  apply lt_of_le_of_lt hs
  change C*δ < ε
  have hdε : δ ≤ ε/(C+1) := min_le_right _ _
  have hh := (le_div_iff₀ (show 0 < C+1 by linarith)).mp hdε
  nlinarith

/-- Translation Pohozaev for the original positive solution, on a disk
strictly inside the original domain. -/
theorem solution_vector_pohozaev_zero (D : Domain) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q)
    {a : E} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region) :
    nonlinearForce p q Z.u Z.v a r=0 := by
  have hh := local_cross_pohozaev_vector hp hq hr
    (fun x hx => Z.smooth_u x (hball hx)) (fun x hx => Z.smooth_v x (hball hx))
    (W := fun _ => 0) continuousOn_const
    (by intro x hx; simpa [max_eq_left (Z.positive_v x (hball hx)).le] using Z.equation_u x (hball hx))
    (by intro x hx; simpa [max_eq_left (Z.positive_u x (hball hx)).le] using Z.equation_v x (hball hx))
  simpa using hh

/-- The scaled nonlinear energy is the product of scaled value and scaled
source divided by the corresponding exponent plus one. -/
theorem scaled_nonlinearEnergy_bound {p q s M δ : ℝ} {u v : E → ℝ} {x : E}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hu : 0 < u x) (hv : 0 < v x)
    (hbu : |s*u x| ≤ M) (hbv : |s*v x| ≤ M)
    (hfu : s*(u x)^q ≤ δ) (hfv : s*(v x)^p ≤ δ) :
    |s^2*nonlinearEnergy p q u v x| ≤ 2*M*δ := by
  have hnon : 0 ≤ nonlinearEnergy p q u v x := by
    unfold nonlinearEnergy
    positivity
  have hu0 : 0 ≤ s*u x := mul_nonneg hs hu.le
  have hv0 : 0 ≤ s*v x := mul_nonneg hs hv.le
  have hU : s^2*(u x)^(q+1) ≤ M*δ := by
    rw [Real.rpow_add_one hu.ne']
    calc
      s^2*((u x)^q*u x) = (s*u x)*(s*(u x)^q) := by ring
      _ ≤ M*δ := mul_le_mul ((le_abs_self _).trans hbu) hfu
        (mul_nonneg hs (Real.rpow_nonneg hu.le q)) hM
  have hV : s^2*(v x)^(p+1) ≤ M*δ := by
    rw [Real.rpow_add_one hv.ne']
    calc
      s^2*((v x)^p*v x) = (s*v x)*(s*(v x)^p) := by ring
      _ ≤ M*δ := mul_le_mul ((le_abs_self _).trans hbv) hfv
        (mul_nonneg hs (Real.rpow_nonneg hv.le p)) hM
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) hnon)]
  unfold nonlinearEnergy
  rw [max_eq_left hu.le,max_eq_left hv.le,mul_add,←mul_div_assoc,←mul_div_assoc]
  have hqu : s^2*(u x)^(q+1)/(q+1) ≤ M*δ := by
    apply (div_le_iff₀ (by linarith : 0 < q+1)).mpr
    exact hU.trans (by nlinarith [mul_nonneg hM hδ])
  have hpv : s^2*(v x)^(p+1)/(p+1) ≤ M*δ := by
    apply (div_le_iff₀ (by linarith : 0 < p+1)).mpr
    exact hV.trans (by nlinarith [mul_nonneg hM hδ])
  linarith

end PlanarArxiv.Concentration
