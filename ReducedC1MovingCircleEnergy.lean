import ReducedC1CircleEnergy
import ReducedC1CompactIntegral
import ReducedCircleStability
import ReducedVectorPohozaev

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

def circleEnergyFirstVariation (R p q : ℝ) (U V DU DV : ℝ → ℝ) : E :=
  R • ∫ θ in -Real.pi..Real.pi,
    ((max (U θ) 0)^q*DU θ+(max (V θ) 0)^p*DV θ) • circleNormal θ

theorem circleEnergy_integral_hasDerivAt {S : Set ℝ} (hS : IsOpen S)
    {t₀ p q : ℝ} (ht : t₀ ∈ S) (hp : 0 < p) (hq : 0 < q) (R : ℝ)
    (U V DU DV : ℝ → ℝ → ℝ)
    (hU : ContinuousOn (fun z : ℝ×ℝ => U z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hV : ContinuousOn (fun z : ℝ×ℝ => V z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDU : ContinuousOn (fun z : ℝ×ℝ => DU z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDV : ContinuousOn (fun z : ℝ×ℝ => DV z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hdU : ∀ t ∈ S,∀ θ ∈ Icc (-Real.pi) Real.pi,HasDerivAt (fun s => U s θ) (DU t θ) t)
    (hdV : ∀ t ∈ S,∀ θ ∈ Icc (-Real.pi) Real.pi,HasDerivAt (fun s => V s θ) (DV t θ) t) :
    HasDerivAt (fun t => R • ∫ θ in -Real.pi..Real.pi,
      ((max (U t θ) 0)^(q+1)/(q+1)+(max (V t θ) 0)^(p+1)/(p+1)) • circleNormal θ)
      (circleEnergyFirstVariation R p q (U t₀) (V t₀) (DU t₀) (DV t₀)) t₀ := by
  have hn : ContinuousOn (fun z : ℝ×ℝ => circleNormal z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    (circleNormal_continuous.comp continuous_snd).continuousOn
  have hUm : ContinuousOn (fun z : ℝ×ℝ => max (U z.1 z.2) 0) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    fun z hz => (hU z hz).max continuousWithinAt_const
  have hVm : ContinuousOn (fun z : ℝ×ℝ => max (V z.1 z.2) 0) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    fun z hz => (hV z hz).max continuousWithinAt_const
  have hUq := hUm.rpow_const (fun _ _ => Or.inr hq.le)
  have hVp := hVm.rpow_const (fun _ _ => Or.inr hp.le)
  have hUq1 := hUm.rpow_const (fun _ _ => Or.inr (show 0 ≤ q+1 by linarith))
  have hVp1 := hVm.rpow_const (fun _ _ => Or.inr (show 0 ≤ p+1 by linarith))
  have hF := ((hUq1.div_const (q+1)).add (hVp1.div_const (p+1))).smul hn
  have hF' := ((hUq.mul hDU).add (hVp.mul hDV)).smul hn
  have hd := ReducedC1.compact_interval_parameter_hasDerivAt hS ht
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])
    (fun t θ => ((max (U t θ) 0)^(q+1)/(q+1)+(max (V t θ) 0)^(p+1)/(p+1)) • circleNormal θ)
    (fun t θ => ((max (U t θ) 0)^q*DU t θ+(max (V t θ) 0)^p*DV t θ) • circleNormal θ)
    hF hF' (fun t htS θ hθ =>
      (scalar_circle_energy_hasDerivAt hp hq (hdU t htS θ hθ) (hdV t htS θ hθ)).smul_const (circleNormal θ))
  exact hd.const_smul R

/-- Literal moving-circle energy flux with its actual scalar field
velocities. Fixed parametrization preserves its normal and arclength. -/
theorem moving_circleEnergyFlux_hasDerivAt {S : Set ℝ} (hS : IsOpen S)
    {t₀ p q : ℝ} (ht : t₀ ∈ S) (hp : 0 < p) (hq : 0 < q) (R : ℝ)
    (ξ : ℝ → E) (u v : ℝ → E → ℝ) (DU DV : ℝ → ℝ → ℝ)
    (hU : ContinuousOn (fun z : ℝ×ℝ => u z.1 (ξ z.1+R • circleNormal z.2))
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hV : ContinuousOn (fun z : ℝ×ℝ => v z.1 (ξ z.1+R • circleNormal z.2))
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDU : ContinuousOn (fun z : ℝ×ℝ => DU z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDV : ContinuousOn (fun z : ℝ×ℝ => DV z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hdU : ∀ t ∈ S,∀ θ ∈ Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => u s (ξ s+R • circleNormal θ)) (DU t θ) t)
    (hdV : ∀ t ∈ S,∀ θ ∈ Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => v s (ξ s+R • circleNormal θ)) (DV t θ) t) :
    HasDerivAt (fun t => circleEnergyFlux (ξ t) R (nonlinearEnergy p q (u t) (v t)))
      (circleEnergyFirstVariation R p q (fun θ => u t₀ (ξ t₀+R • circleNormal θ))
        (fun θ => v t₀ (ξ t₀+R • circleNormal θ)) (DU t₀) (DV t₀)) t₀ :=
  circleEnergy_integral_hasDerivAt hS ht hp hq R
    (fun t θ => u t (ξ t+R • circleNormal θ))
    (fun t θ => v t (ξ t+R • circleNormal θ)) DU DV hU hV hDU hDV hdU hdV

/-- Integrating the actual first variation preserves its uniform decay.
The common threshold precedes the fields, velocities, ratio and circle radius. -/
theorem circleEnergyFirstVariation_uniform_decay {k₀ D : ℝ} (hk : 0 < k₀) (hD : 0 < D) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ R : ℝ, P ≤ p → k₀ ≤ κ → 0 ≤ R →
      ∀ U V DU DV : ℝ → ℝ,
      (∀ θ,|U θ| ≤ D/p) → (∀ θ,|V θ| ≤ D/p) →
      (∀ θ,|DU θ| ≤ D/p) → (∀ θ,|DV θ| ≤ D/p) →
      ‖p^2 • circleEnergyFirstVariation R p (κ*p) U V DU DV‖ ≤ 2*Real.pi*R/p := by
  obtain ⟨P,hP,hpoint⟩ := scalar_circle_energy_derivative_uniform_decay hk hD
  refine ⟨P,hP,?_⟩
  intro p κ R hp hκ hR U V DU DV hU hV hDU hDV
  have hnorm (θ : ℝ) :
      ‖p^2 • (((max (U θ) 0)^(κ*p)*DU θ+(max (V θ) 0)^p*DV θ) • circleNormal θ)‖ ≤ 1/p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p),norm_smul,
      Real.norm_eq_abs,circleNormal_norm,mul_one]
    exact hpoint p κ (U θ) (V θ) (DU θ) (DV θ) hp hκ (hU θ) (hV θ) (hDU θ) (hDV θ)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (fun θ _ => hnorm θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi- -Real.pi)]
    ring
  rw [hlen] at hi
  unfold circleEnergyFirstVariation
  rw [smul_comm (p^2) R,← intervalIntegral.integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left hi hR).trans_eq (by ring)

end RadialPower.ReducedEquations
