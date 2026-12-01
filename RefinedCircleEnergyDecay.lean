import RefinedScalarEnergyDecay
import ReducedC1MovingCircleEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ReducedEquations
open ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem refined_circle_integral_norm_le {R b:ℝ} (hR:0≤R) (f:ℝ→E)
    (hf:∀θ,‖f θ‖≤b) :
    ‖R • ∫ θ in -Real.pi..Real.pi,f θ‖≤2*Real.pi*R*b := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (fun θ _=>hf θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0<Real.pi- -Real.pi)]
    ring
  rw [hlen] at hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left hi hR).trans_eq (by ring)

/-- The true scalar energy flux and its true first variation both decay
at every prescribed epsilon power, with a common field-independent threshold. -/
theorem circleEnergy_uniform_epsilon_decay {k₀ k₁ D a:ℝ}
    (hk₀:0<k₀) (hD:0≤D) (ha:0≤a) :
    ∃P:ℝ,0<P ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→
      2≤p ∧ 2≤κ*p ∧ ∀R:ℝ,0≤R→∀U V DU DV:ℝ→ℝ,
      (∀θ,|U θ|≤D/p ∧ |V θ|≤D/p ∧ |DU θ|≤D/p ∧ |DV θ|≤D/p) →
      ‖p^2 • (R • ∫ θ in -Real.pi..Real.pi,
        ((max (U θ) 0)^(κ*p+1)/(κ*p+1)+(max (V θ) 0)^(p+1)/(p+1)) • circleNormal θ)‖≤
        2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a ∧
      ‖p^2 • circleEnergyFirstVariation R p (κ*p) U V DU DV‖≤
        2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a := by
  obtain ⟨P,hP,hpoint⟩ := scalar_circle_energy_uniform_epsilon_decay hk₀ hD ha
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ
  obtain ⟨hp2,hq2,h⟩ := hpoint p κ hp hκ
  refine ⟨hp2,hq2,?_⟩
  intro R hR U V DU DV hval
  have hnorm θ := h (U θ) (V θ) (DU θ) (DV θ)
    (hval θ).1 (hval θ).2.1 (hval θ).2.2.1 (hval θ).2.2.2
  constructor
  · rw [smul_comm (p^2) R,←intervalIntegral.integral_smul]
    apply refined_circle_integral_norm_le hR
    intro θ
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p),norm_smul,
      Real.norm_eq_abs,circleNormal_norm,mul_one]
    exact (hnorm θ).1
  · unfold circleEnergyFirstVariation
    rw [smul_comm (p^2) R,←intervalIntegral.integral_smul]
    apply refined_circle_integral_norm_le hR
    intro θ
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p),norm_smul,
      Real.norm_eq_abs,circleNormal_norm,mul_one]
    exact (hnorm θ).2

end RadialPower.ReducedEquations
