import ReducedC1MovingCircleEnergy
import ReducedC1StressCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem circleStressFirstVariation_smul (R p : ℝ) (A B DA DB : ℝ → E) :
    circleStressFirstVariation R (fun θ => p • A θ) (fun θ => p • B θ)
      (fun θ => p • DA θ) (fun θ => p • DB θ) =
      (p^2) • circleStressFirstVariation R A B DA DB := by
  unfold circleStressFirstVariation crossStressFirstVariation
  simp_rw [crossStress_smul_smul,←smul_add]
  rw [intervalIntegral.integral_smul,smul_smul,smul_smul]
  congr 1
  ring

/-- The scaled derivative error follows from the four actual field/mixed
jet errors and the scalar circle values and velocities. The common p
threshold is chosen before all circle fields and baseline fields. -/
theorem nonlinearForce_firstVariation_uniform_error
    {k₀ D : ℝ} (hk₀ : 0<k₀) (hD : 0<D) :
    ∃ P : ℝ,0<P ∧ ∀ p≥P,∀ κ, k₀≤κ → ∀ R M δ,
    0≤R → 0≤M → 0≤δ →
    ∀ A B DA DB A₀ B₀ DA₀ DB₀ : ℝ → E,
    Continuous A → Continuous B → Continuous DA → Continuous DB →
    Continuous A₀ → Continuous B₀ → Continuous DA₀ → Continuous DB₀ →
    (∀ θ,‖p • A θ-A₀ θ‖≤δ) → (∀ θ,‖p • B θ-B₀ θ‖≤δ) →
    (∀ θ,‖p • DA θ-DA₀ θ‖≤δ) → (∀ θ,‖p • DB θ-DB₀ θ‖≤δ) →
    (∀ θ,‖p • B θ‖≤M) → (∀ θ,‖DA₀ θ‖≤M) →
    (∀ θ,‖p • DB θ‖≤M) → (∀ θ,‖A₀ θ‖≤M) →
    ∀ U V DU DV : ℝ → ℝ,
    (∀ θ,|U θ|≤D/p ∧ |V θ|≤D/p ∧ |DU θ|≤D/p ∧ |DV θ|≤D/p) →
    ‖(p^2) • (circleStressFirstVariation R A B DA DB+
        circleEnergyFirstVariation R p (κ*p) U V DU DV)-
      circleStressFirstVariation R A₀ B₀ DA₀ DB₀‖ ≤
        24*Real.pi*R*M*δ+2*Real.pi*R/p := by
  obtain ⟨P,hP,henergy⟩ := circleEnergyFirstVariation_uniform_decay hk₀ hD
  refine ⟨P,hP,?_⟩
  intro p hp κ hκ R M δ hR hM hδ A B DA DB A₀ B₀ DA₀ DB₀
    hA hB hDA hDB hA₀ hB₀ hDA₀ hDB₀ heA heB heDA heDB hbM hdaM hdbM haM U V DU DV hvals
  have hs := circleStressFirstVariation_difference_le hR hM hδ
    (hA.const_smul p) (hB.const_smul p) (hDA.const_smul p) (hDB.const_smul p)
    hA₀ hB₀ hDA₀ hDB₀ heA heB heDA heDB hbM hdaM hdbM haM
  change ‖circleStressFirstVariation R (fun θ => p • A θ) (fun θ => p • B θ)
      (fun θ => p • DA θ) (fun θ => p • DB θ)-circleStressFirstVariation R A₀ B₀ DA₀ DB₀‖ ≤ _ at hs
  rw [circleStressFirstVariation_smul] at hs
  have he := henergy p κ R hp hκ hR U V DU DV
    (fun θ => (hvals θ).1) (fun θ => (hvals θ).2.1)
    (fun θ => (hvals θ).2.2.1) (fun θ => (hvals θ).2.2.2)
  rw [smul_add,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hs he)

end RadialPower.ReducedEquations
