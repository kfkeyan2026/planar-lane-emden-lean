import PaperIdentificationEnergySource
import PaperIdentificationPhysicalMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The exact planar energy Jacobian is A B / p, from the same
normalization balance as the ordinary source. -/
theorem normalized_core_energy_integral {p q δ A B R : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hbal : δ^2*p*A^q/B=1) (w : Plane→ℝ) (ξ : Plane)
    (hw : ∀z∈ball ξ R,0 ≤ w z) :
    p*(∫z in ball ξ R,(w z)^(q+1)) =
      A*B*(∫y,(ball (0:Plane) (R/δ)).indicator
        (fun z=>normalizedEnergySource q (q*(w (ξ+δ • z)/A-1))) y) := by
  have hAq : 0 < A^q := Real.rpow_pos_of_pos hA q
  have hcoef : p*δ^2=B/A^q := by
    have hh := (div_eq_one_iff_eq hB.ne').mp hbal
    apply (eq_div_iff hAq.ne').mpr
    nlinarith only [hh]
  rw [integral_indicator measurableSet_ball]
  calc
    _ = (p*δ^2)*(∫z in ball (0:Plane) (R/δ),(w (ξ+δ • z))^(q+1)) := by
      rw [plane_core_integral_affine _ hδ ξ R]
      ring
    _ = A*B*(∫z in ball (0:Plane) (R/δ),normalizedEnergySource q (q*(w (ξ+δ • z)/A-1))) := by
      rw [←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hwz := hw _ ((affine_core_mem_iff hδ ξ z R).mpr hz)
      have hn : 1+q*(w (ξ+δ • z)/A-1)/q=w (ξ+δ • z)/A := by
        field_simp
        ring
      rw [hcoef,normalizedEnergySource,hn,max_eq_left (div_nonneg hwz hA.le),
        Real.div_rpow hwz hA.le,Real.rpow_add hA,Real.rpow_one]
      field_simp [hA.ne',hAq.ne']

theorem normalized_core_energy_integrable {p R : ℝ} (hp : 0 < p)
    {f : Plane→ℝ} (hf : ContinuousOn f (closedBall (0:Plane) R)) :
    Integrable ((ball (0:Plane) R).indicator (fun y=>normalizedEnergySource p (f y))) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  exact (((normalizedEnergySource_continuous hp).comp_continuousOn hf).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem LogSourceErrorBound.energy_integral_difference {γ δ C : ℝ} {f g : Plane→ℝ}
    (h : LogSourceErrorBound γ δ C (fun z=>f z-g z)) (hf : Integrable f) :
    Integrable g ∧ |(∫z,f z)-(∫z,g z)| ≤ C*δ^γ := by
  have hg : Integrable g := by
    have he : g=f-(fun z=>f z-g z) := by funext z; simp only [Pi.sub_apply,sub_sub_cancel]
    rw [he]
    exact hf.sub h.1
  refine ⟨hg,?_⟩
  have hh := h.integral_bounds.2.1
  rwa [integral_sub hf hg] at hh

end PlanarArxiv.Multicore
