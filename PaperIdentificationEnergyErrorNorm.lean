import PaperIdentificationEnergySource
import PaperIdentificationSourceErrorNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The same actual radial error controls the physical energy density in
absolute integral and logarithmic moment norms. The only density bounds
are those of the already controlled ordinary sources. -/
theorem core_energy_error_norm {m γ r : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hm : 2 < m-γ) (hr : 0 < r) :
    ∃ K > 0, ∀ p δ C E H B : ℝ, 1 < p → 0 < δ →
      0 ≤ C → 0 ≤ E → 0 ≤ H → 0 ≤ B →
      ∀ a b h : Plane → ℝ, Continuous a → ContinuousOn b (closedBall (0:Plane) (r/δ)) →
      (∀z, powerSource p (a z) ≤ C*(1+‖z‖)^(-m)) →
      (∀z∈ball (0:Plane) (r/δ), powerSource p (b z) ≤ C*(1+‖z‖)^(-m)) →
      (∀z, max (1+a z/p) 0 ≤ B) →
      (∀z, |h z| ≤ H*min (δ*‖z‖) 1) →
      (∀z∈ball (0:Plane) (r/δ), |b z-a z-h z| ≤ E*δ^γ*ell z) →
      let F := fun z => (ball (0:Plane) (r/δ)).indicator
        (fun z=>normalizedEnergySource p (b z)) z-normalizedEnergySource p (a z)
      Integrable F ∧ Integrable (fun z=>(1+|Real.log ‖z‖|)*|F z|) ∧
      (∀z, |F z| ≤ K*(C*(2*E+2*H)+B*C*r^(-γ))*δ^γ) ∧
      (∫z,(1+|Real.log ‖z‖|)*|F z|) ≤ K*(C*(2*E+2*H)+B*C*r^(-γ))*δ^γ := by
  obtain ⟨K,hK,hbound⟩ := core_source_error_norm hγ hγ1 hm hr
  refine ⟨K,hK,?_⟩
  intro p δ C E H B hp hδ hC hE hH hB a b h ha hb hsa hsb hbase hh he
  have hp0 : 0 < p := by linarith
  let t := (p+1)/p
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t ≤ 2 := by
    dsimp [t]
    apply (div_le_iff₀ hp0).mpr
    linarith
  have hcf : ∀z, |truncatedMeanSlope (p+1) (r/δ)
      (fun z=>t*a z) (fun z=>t*b z) z| ≤ C*(1+‖z‖)^(-m) := by
    intro z
    by_cases hz : z∈ball (0:Plane) (r/δ)
    · rw [truncatedMeanSlope,indicator_of_mem hz]
      exact energy_rescaled_mean_slope_bound hp (a z) (b z) (hsa z) (hsb z hz)
    · rw [truncatedMeanSlope,indicator_of_notMem hz,abs_zero]
      positivity
  have hh' : ∀z, |t*h z| ≤ (2*H)*min (δ*‖z‖) 1 := by
    intro z
    rw [abs_mul,abs_of_nonneg ht]
    calc
      _ ≤ t*(H*min (δ*‖z‖) 1) := mul_le_mul_of_nonneg_left (hh z) ht
      _ ≤ 2*(H*min (δ*‖z‖) 1) := mul_le_mul_of_nonneg_right ht2 (by positivity)
      _ = _ := by ring
  have he' : ∀z∈ball (0:Plane) (r/δ),
      |t*b z-t*a z-t*h z| ≤ (2*E)*δ^γ*ell z := by
    intro z hz
    rw [show t*b z-t*a z-t*h z=t*(b z-a z-h z) by ring,abs_mul,abs_of_nonneg ht]
    calc
      _ ≤ t*(E*δ^γ*ell z) := mul_le_mul_of_nonneg_left (he z hz) ht
      _ ≤ 2*(E*δ^γ*ell z) := mul_le_mul_of_nonneg_right ht2
        (mul_nonneg (by positivity) (zero_le_one.trans (one_le_ell z)))
      _ = _ := by ring
  have hs' : ∀z, |powerSource (p+1) (t*a z)| ≤ (B*C)*(1+‖z‖)^(-m) := by
    intro z
    rw [←normalizedEnergySource_as_source hp0]
    exact (normalizedEnergySource_bound hp0 (a z) (hbase z)).trans
      ((mul_le_mul_of_nonneg_left (hsa z) hB).trans_eq (by ring))
  have hout := hbound (p+1) δ C (2*E) (2*H) (B*C) (by linarith) hδ
    hC (by positivity) (by positivity) (by positivity)
    (fun z=>t*a z) (fun z=>t*b z) (fun z=>t*h z)
    (continuous_const.mul ha) (continuousOn_const.mul hb) hcf hh' he' hs'
  simpa only [t,←normalizedEnergySource_as_source hp0] using hout

end PlanarArxiv.Multicore
