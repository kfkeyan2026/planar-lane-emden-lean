import DiskEndpointInnerLocalSources

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

def pairC2Distance {p q τ σ : ℝ} (a : PowerSolution p q τ) (b : EndpointRadial.Solution σ)
    (x : RadialLaplacian.Plane) : ℝ :=
  |a.z ‖x‖-b.z ‖x‖|+|a.w ‖x‖-b.w ‖x‖| +
    ‖fderiv ℝ (fun y : RadialLaplacian.Plane => a.z ‖y‖) x-
      fderiv ℝ (fun y : RadialLaplacian.Plane => b.z ‖y‖) x‖ +
    ‖fderiv ℝ (fun y : RadialLaplacian.Plane => a.w ‖y‖) x-
      fderiv ℝ (fun y : RadialLaplacian.Plane => b.w ‖y‖) x‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.z ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.z ‖y‖)) x‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.w ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.w ‖y‖)) x‖

/-- The local finite-to-endpoint approximation controls the actual values,
Frechet derivatives and Hessians, uniformly down to the Gaussian parameter. -/
theorem local_C2_bound (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀p q τ : ℝ,
      1 < p → 1 < q → 1/p ≤ δ → 1/q ≤ δ → 0 ≤ τ → τ ≤ T →
      ∀a : PowerSolution p q τ, ∀b : EndpointRadial.Solution τ,
      ∀x : RadialLaplacian.Plane,‖x‖ ≤ R → pairC2Distance a b x ≤ K*(1/p+1/q) := by
  obtain ⟨δ₁,V,hδ₁,hV,hval⟩ := local_value_bound T R hT hR
  obtain ⟨δ₂,D,hδ₂,hD,hsrc⟩ := local_source_bound T R hT hR
  let K := V+(R+5)*D
  refine ⟨min δ₁ δ₂,K,lt_min hδ₁ hδ₂,by dsimp [K]; positivity,?_⟩
  intro p q τ hp hq hpd hqd hτ hτT a b x hx
  have hp0 := zero_lt_one.trans hp
  have hq0 := zero_lt_one.trans hq
  let H := D*(1/p+1/q)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hboth := hsrc p q τ hp0 hq0 (hpd.trans (min_le_right _ _))
    (hqd.trans (min_le_right _ _)) hτ hτT a b
  have hU : ∀r∈Icc 0 R,|-powerSource p (a.w r)-(-Real.exp (b.w r))| ≤ H := by
    intro r hr
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hboth r hr)
  have hW : ∀r∈Icc 0 R,|-(τ*powerSource q (a.z r))-(-(τ*Real.exp (b.z r)))| ≤ H := by
    intro r hr
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hboth r hr)
  have hv := hval p q τ hp0 hq0 (hpd.trans (min_le_left _ _))
    (hqd.trans (min_le_left _ _)) hτ hτT a b ‖x‖ ⟨norm_nonneg x,hx⟩
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := a.source_quadratic_remainders hp hq hτ
  have hdu := a.equation_z.planar_gradient_difference_bound b.equation_z a.initial_dz b.initial_dz hR hU hx
  have hdw := a.equation_w.planar_gradient_difference_bound b.equation_w a.initial_dw b.initial_dw hR hW hx
  have hhu := a.equation_z.planar_hessian_difference_bound b.equation_z a.initial_dz b.initial_dz
    hM (b.source_quadratic_remainders hτ).1 hH hR hU hx
  have hhw := a.equation_w.planar_hessian_difference_bound b.equation_w a.initial_dw b.initial_dw
    hN (b.source_quadratic_remainders hτ).2 hH hR hW hx
  have hb := mul_le_mul_of_nonneg_left hx hH
  dsimp only [pairC2Distance,K,H] at *
  nlinarith only [hv,hdu,hdw,hhu,hhw,hb]

end DiskEndpointInner
