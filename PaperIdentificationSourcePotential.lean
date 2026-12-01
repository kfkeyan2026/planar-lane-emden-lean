import PaperIdentificationPotentialEnvelope
import PaperLogPotentialDifferentiability
import PaperLogInverseEquicontinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem decaying_source_potential_regular {m C:ℝ} (hm:2 < m) (hC:0≤C)
    {g:Plane→ℝ} (hg:AEStronglyMeasurable g volume)
    (hd:∀ᵐz ∂volume,|g z|≤C*(1+‖z‖)^(-m)) :
    Continuous (bridgePotential g) ∧
    HasFDerivAt (bridgePotential g) (innerSL ℝ (bridgeGradient g)) 0 ∧
    (∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*g z)) := by
  obtain ⟨K,_hK,hest⟩:=power_envelope_potential_bound hm
  have he:=hest C g hC hg hd
  have hb:∀ᵐz ∂volume,|g z|≤C := by
    filter_upwards [hd] with z hz
    exact hz.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z])
          (by linarith : -m≤0)) hC)
  exact ⟨continuous_bridgePotential hg ⟨C,hb⟩ he.2.1,
    bridgePotential_hasFDerivAt_zero g hg he.1 C hC hb he.2.1,
    fun y=>bridgePotential_integrable g C hg hb he.2.1 y⟩

theorem bridgePotential_add_source (f g:Plane→ℝ) (y:Plane)
    (hf:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*f z))
    (hg:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*g z)) :
    bridgePotential (fun z=>f z+g z) y=bridgePotential f y+bridgePotential g y := by
  unfold bridgePotential
  simp_rw [mul_add]
  rw [integral_add hf hg]
  ring

theorem bridgePotential_sub_source (f g:Plane→ℝ) (y:Plane)
    (hf:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*f z))
    (hg:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*g z)) :
    bridgePotential (fun z=>f z-g z) y=bridgePotential f y-bridgePotential g y := by
  unfold bridgePotential
  simp_rw [mul_sub]
  rw [integral_sub hf hg]
  ring

end PlanarArxiv.Multicore
