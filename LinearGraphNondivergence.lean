import ProjectionGraphH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual graph-flattened divergence form implies the nondivergence
identity for its genuine H2 witnesses. The derivative of the graph slope
and both mixed-derivative contributions are retained with their signs. -/
theorem graph_H2_nondivergence_ae {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, (w.weakGrad x 0-deriv χ (x 0)*w.weakGrad x 1)*
          fderiv ℝ φ x (EuclideanSpace.single 0 1) +
        (-deriv χ (x 0)*w.weakGrad x 0+(1+deriv χ (x 0)^2)*w.weakGrad x 1)*
          fderiv ℝ φ x (EuclideanSpace.single 1 1)) = ∫ x in Ω, g x*φ x) :
    ∀ᵐ x ∂volume.restrict Ω,
      -((wd 0).weakGrad x 0+(wd 1).weakGrad x 1) =
        g x-deriv (deriv χ) (x 0)*w.weakGrad x 1-
          2*deriv χ (x 0)*(wd 1).weakGrad x 0+deriv χ (x 0)^2*(wd 1).weakGrad x 1 := by
  have hUy := weak_mixed_partial_commute (w.isWeakGrad 0) (w.isWeakGrad 1) ((wd 1).isWeakGrad 0)
  obtain ⟨hN,hweak⟩ := graph_normal_weak_derivative hΩ hχ.deriv' hc.deriv
    (w.weakGrad_component_memLp 0) (w.weakGrad_component_memLp 1)
    ((wd 0).weakGrad_component_memLp 0) ((wd 1).weakGrad_component_memLp 0)
    hg ((wd 0).isWeakGrad 0) ((wd 1).isWeakGrad 0) hUy heq
  have he := ((wd 1).isWeakGrad 1).ae_eq hΩ hweak
    (((wd 1).weakGrad_component_memLp 1).locallyIntegrable (by norm_num))
    (hN.locallyIntegrable (by norm_num))
  filter_upwards [he] with x hx
  have hden : (1:ℝ)+deriv χ (x 0)^2 ≠ 0 := by positivity
  have hx' := (eq_div_iff hden).mp hx
  nlinarith only [hx']

/-- The principal perturbation is small whenever the actual chart slope
is small. Its lower-order slope derivative remains in the separate source. -/
theorem graph_principal_perturbation_bound {a H01 H11 s M : ℝ}
    (hs : 0 ≤ s) (ha : |a| ≤ s) (h01 : |H01| ≤ M) (h11 : |H11| ≤ M) :
    |-2*a*H01+a^2*H11| ≤ (2*s+s^2)*M := by
  have haa : a^2 ≤ s^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hs).mpr ha
  calc
    _ ≤ |-2*a*H01|+|a^2*H11| := abs_add_le _ _
    _ = 2*|a| * |H01|+a^2*|H11| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
      norm_num
    _ ≤ 2*s*M+s^2*M := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) h01 (abs_nonneg _) (by positivity))
        (mul_le_mul haa h11 (abs_nonneg _) (sq_nonneg s))
    _ = _ := by ring

end RadialPower.ProjectedLinear
