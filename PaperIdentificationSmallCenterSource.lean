import PaperIdentificationPotentialEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem min_linear_one_le_rpow {t γ : ℝ} (ht : 0 ≤ t)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) : min t 1 ≤ t^γ := by
  by_cases h : t ≤ 1
  · rw [min_eq_left h]
    exact Real.self_le_rpow_of_le_one ht h hγ1
  · rw [min_eq_right (le_of_not_ge h)]
    exact Real.one_le_rpow (le_of_not_ge h) hγ

/-- A globally bounded centered Lipschitz error is small after multiplication
by a decaying coefficient. This is the source K h left after subtracting
the regular forcing before applying the logarithmic inverse estimate. -/
theorem small_center_coefficient_envelope {m γ δ C B : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {c h : Plane → ℝ} (hc : ∀z, |c z| ≤ C*(1+‖z‖)^(-m))
    (hh : ∀z, |h z| ≤ B*min (δ*‖z‖) 1) :
    ∀z, |c z*h z| ≤ (C*B*δ^γ)*(1+‖z‖)^(-(m-γ)) := by
  intro z
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hx : 0 < (1:ℝ)+‖z‖ := by positivity
  have hmin : min (δ*‖z‖) 1 ≤ δ^γ*(1+‖z‖)^γ := by
    calc
      _ ≤ (δ*‖z‖)^γ := min_linear_one_le_rpow (mul_nonneg hδ hr) hγ hγ1
      _ = δ^γ*‖z‖^γ := Real.mul_rpow hδ hr
      _ ≤ δ^γ*(1+‖z‖)^γ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr (by linarith) hγ) (Real.rpow_nonneg hδ _)
  rw [abs_mul]
  calc
    |c z| *|h z| ≤ (C*(1+‖z‖)^(-m))*(B*(δ^γ*(1+‖z‖)^γ)) :=
      mul_le_mul (hc z) ((hh z).trans (mul_le_mul_of_nonneg_left hmin hB))
        (abs_nonneg _) (by positivity)
    _ = (C*B*δ^γ)*((1+‖z‖)^(-m)*(1+‖z‖)^γ) := by ring
    _ = _ := by rw [←Real.rpow_add hx]; congr 2; ring

theorem small_center_potential_bound {m γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hm : 2 < m-γ) :
    ∃ K > 0, ∀ (δ C B : ℝ), 0 ≤ δ → 0 ≤ C → 0 ≤ B →
      ∀c h:Plane→ℝ, AEStronglyMeasurable c volume → AEStronglyMeasurable h volume →
      (∀z, |c z| ≤ C*(1+‖z‖)^(-m)) →
      (∀z, |h z| ≤ B*min (δ*‖z‖) 1) →
      Integrable (fun z=>c z*h z) ∧
      Integrable (fun z=>(1+|Real.log ‖z‖|)*|c z*h z|) ∧
      (∫z,(1+|Real.log ‖z‖|)*|c z*h z|) ≤ K*C*B*δ^γ ∧
      (∀y,|bridgePotential (fun z=>c z*h z) y| ≤ K*C*B*δ^γ*ell y) ∧
      ‖bridgeGradient (fun z=>c z*h z)‖ ≤ K*C*B*δ^γ := by
  obtain ⟨K,hK,hbound⟩ := power_envelope_potential_bound hm
  refine ⟨K,hK,?_⟩
  intro δ C B hδ hC hB c h hc hh hd he
  have hA : 0 ≤ C*B*δ^γ := by positivity
  simpa only [mul_assoc] using hbound (C*B*δ^γ) (fun z=>c z*h z) hA (hc.mul hh)
    (Eventually.of_forall (small_center_coefficient_envelope hγ hγ1 hδ hC hB hd he))

end PlanarArxiv.Multicore
