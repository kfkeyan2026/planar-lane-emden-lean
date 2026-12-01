import NonlinearProfilePlanarJets
import ProjectionActualSlope
import LinearPhysicalTranslationIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.TubeModulation
open NonlinearFixedPoint ProjectionTail LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual finite profile has a uniform gradient bound on the whole plane,
including the centre. Compact regularity and the actual flux majorant supply
the two regions; no derivative bound is an assumption. -/
theorem actual_profile_global_gradient {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      ∀ a : PowerSolution p (κ*p) s, ∀ x : E,
        ‖fderiv ℝ (fun y : E => a.u ‖y‖) x‖ +
          ‖fderiv ℝ (fun y : E => a.v ‖y‖) x‖ ≤ C := by
  obtain ⟨P,M,hP,hM,hbound⟩ := uniform_mass_and_slope hJ hk₀ hm
  refine ⟨P,(1+Real.exp u)*6+M,hP,by positivity,?_⟩
  intro p κ s hp hκ hs a x
  obtain ⟨hp1,hq1,_hstart,ha⟩ := hbound p κ s hp hκ hs
  by_cases hx : ‖x‖ ≤ 1
  · have h := (finitePower_compact_planar_jets a hp1 hq1 hs.2 (R:=1)
      (by norm_num)).2.2 x hx
    have hnU := norm_nonneg (fderiv ℝ (fderiv ℝ (fun y : E => a.u ‖y‖)) x)
    have hnV := norm_nonneg (fderiv ℝ (fderiv ℝ (fun y : E => a.v ‖y‖)) x)
    norm_num at h
    linarith
  · have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
    rw [(radial_hasFDerivAt a.equation_u.derivative a.initial_du x).fderiv,
      (radial_hasFDerivAt a.equation_v.derivative a.initial_dv x).fderiv]
    have hslope := (ha a).2.2.2 ‖x‖ (zero_lt_one.trans hx1)
    have hu := radialDerivative_norm_le a.du x
    have hv := radialDerivative_norm_le a.dv x
    rw [a.equation_u.slope_eq_deriv (norm_nonneg x)] at hu
    rw [a.equation_v.slope_eq_deriv (norm_nonneg x)] at hv
    have hmdiv : M/‖x‖ ≤ M := div_le_self hM.le hx1.le
    have hpC : 0 ≤ (1+Real.exp u)*6 := by positivity
    linarith

/-- The exact physical rescaling identity also holds in operator norm. -/
theorem physical_translation_norm_identity {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0 = 0)
    {p A q δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) (ξ x : E) :
    p*δ*‖fderiv ℝ (physicalRadialComponent A q δ ξ w) x‖ =
      |p*A/q| *‖fderiv ℝ (fun y : E => w ‖y‖) (δ⁻¹ • (x-ξ))‖ := by
  let y : E := δ⁻¹ • (x-ξ)
  have he : ξ+δ • y=x := by
    simp only [y,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  have hCLM : (p*δ) • fderiv ℝ (physicalRadialComponent A q δ ξ w) x =
      (p*A/q) • fderiv ℝ (fun y : E => w ‖y‖) y := by
    ext v
    simpa only [smul_apply,smul_eq_mul,he] using
      physical_translation_identity eqn hd0 p A q hδ ξ y v
  have hn := congrArg norm hCLM
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp hδ.le),y]
    using hn

end RadialPower.TubeModulation


