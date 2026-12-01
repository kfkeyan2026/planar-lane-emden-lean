import PaperMulticoreMovingMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- An actual local height bound controls the same function's true
energy integral by its true source integral. -/
theorem local_energy_le_height_source (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x∈D.region,0<w x)
    {b H : ℝ} (hb : 0<b) {S : Set Plane} (hSm : MeasurableSet S) (hS : S⊆D.region)
    (hheight : ∀ x∈S,w x≤H) :
    (∫ x in S,(w x)^(b+1)) ≤ H*(∫ x in S,(w x)^b) := by
  have hi := (domain_positive_power_integrable D hw hb).mono_set hS
  have hi1 := (domain_positive_power_integrable D hw (by linarith : 0<b+1)).mono_set hS
  rw [←integral_const_mul]
  apply integral_mono_ae hi1 (hi.const_mul _)
  filter_upwards [ae_restrict_mem hSm] with x hx
  rw [Real.rpow_add (hpos x (hS hx)),Real.rpow_one]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hheight x hx)
    (Real.rpow_nonneg (hpos x (hS hx)).le b)

/-- Passing to genuine physical source and energy masses retains the
actual limiting height factor, including moving observation disks. -/
theorem limiting_energy_le_height_source (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀ n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n,∀ x∈D.region,0<w n x)
    (b t H : ℕ → ℝ) (hb : ∀ n,0<b n) (ht : ∀ n,0≤t n)
    (S : ℕ → Set Plane) (hSm : ∀ n,MeasurableSet (S n))
    (hS : ∀ᶠ n in atTop,S n⊆D.region ∧ ∀ x∈S n,w n x≤H n)
    {H₀ θ γ : ℝ} (hHt : Tendsto H atTop (𝓝 H₀))
    (hEt : Tendsto (fun n => t n*(∫ x in S n,(w n x)^(b n+1))) atTop (𝓝 θ))
    (hJt : Tendsto (fun n => t n*(∫ x in S n,(w n x)^(b n))) atTop (𝓝 γ)) :
    θ≤H₀*γ := by
  apply le_of_tendsto_of_tendsto hEt (hHt.mul hJt)
  filter_upwards [hS] with n hn
  have hh := local_energy_le_height_source D (hw n) (hpos n) (hb n) (hSm n) hn.1 hn.2
  have hbnd := mul_le_mul_of_nonneg_left hh (ht n)
  simpa only [mul_left_comm (t n) (H n)] using hbnd

end PlanarArxiv.Multicore
