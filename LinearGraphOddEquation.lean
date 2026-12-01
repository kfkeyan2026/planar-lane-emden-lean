import LinearOddH2Reflection
import LinearGraphNondivergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

def graphOddMixedCoefficient (a : ℝ → ℝ) (x : E) : ℝ :=
  -2 * Real.sign (x 1) * a (x 0)

def graphOddNormalCoefficient (a : ℝ → ℝ) (x : E) : ℝ := a (x 0)^2

theorem oddExtension_congr_ae {f g : E → ℝ}
    (h : f =ᵐ[volume.restrict HP] g) : oddExtension f =ᵐ[volume] oddExtension g := by
  have hu := (ae_eq_restrict_iff_indicator_ae_eq upperHalfPlane_measurable).mp h
  have hr := normalReflection_lower_to_upper.quasiMeasurePreserving.ae_eq_comp h
  have hl := (ae_eq_restrict_iff_indicator_ae_eq lowerHalfPlane_measurable).mp hr
  rw [oddExtension_eq_indicators,oddExtension_eq_indicators]
  exact hu.sub hl

/-- Reflection changes the sign of the mixed coefficient. The normal
principal coefficient remains even; no boundary distribution is inserted. -/
theorem oddExtension_graph_equation (a b : ℝ → ℝ) (g V H10 H11 : E → ℝ) (x : E) :
    oddExtension (fun y => g y-b (y 0)*V y-2*a (y 0)*H10 y+a (y 0)^2*H11 y) x =
      oddExtension (fun y => g y-b (y 0)*V y) x +
        graphOddMixedCoefficient a x * evenExtension H10 x +
        graphOddNormalCoefficient a x * oddExtension H11 x := by
  rcases lt_trichotomy (x 1) 0 with hx | hx | hx
  · simp only [oddExtension,not_lt.mpr hx.le,ite_false,hx,ite_true,evenExtension,
      foldNormal_eq_reflection hx.le,graphOddMixedCoefficient,graphOddNormalCoefficient,
      Real.sign_of_neg hx,normalReflection_apply,normalReflectionFun_zero]
    ring
  · simp [oddExtension,hx,graphOddMixedCoefficient,graphOddNormalCoefficient]
  · simp only [oddExtension,hx,ite_true,evenExtension,foldNormal_eq_self hx.le,
      graphOddMixedCoefficient,graphOddNormalCoefficient,Real.sign_of_pos hx]
    ring

theorem graph_H2_nondivergence_of_variational {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (hg : MemLp g 2 (volume.restrict HP))
    (heq : ∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
      (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in HP, g x*φ x) :
    ∀ᵐ x ∂volume.restrict HP,
      -((wd 0).weakGrad x 0+(wd 1).weakGrad x 1) =
        g x-deriv (deriv χ) (x 0)*w.weakGrad x 1-
          2*deriv χ (x 0)*(wd 1).weakGrad x 0+deriv χ (x 0)^2*(wd 1).weakGrad x 1 := by
  have hΩ : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  apply graph_H2_nondivergence_ae hΩ hχ hc w wd hg
  intro φ hφ hφc hφs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have h := heq φ (compactC1_memH01_generic hΩ hφ1 hφc hφs)
    (compactC1SobolevWitness hΩ hφ1 hφc)
  refine (integral_congr_ae ?_).trans h
  filter_upwards [] with x
  rw [coefficientPlane_inner]
  obtain ⟨h₀,h₁⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (w.weakGrad x)
  simp only [graphCoefficientField,compactC1SobolevWitness,WithLp.ofLp_toLp,h₀,h₁]

/-- The original graph weak equation is reflected into a genuine
whole-plane scalar equation for the actual second Sobolev derivatives. -/
theorem graph_oddH2_actual_equation {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (hg : MemLp g 2 (volume.restrict HP))
    (heq : ∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
      (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in HP, g x*φ x) :
    let wo := oddH2DerivativeWitnesses hu w ht wd
    ∀ᵐ x ∂volume,
      -((wo 0).weakGrad x 0+(wo 1).weakGrad x 1) =
        oddExtension (fun y => g y-deriv (deriv χ) (y 0)*w.weakGrad y 1) x +
          graphOddMixedCoefficient (deriv χ) x * (wo 1).weakGrad x 0 +
          graphOddNormalCoefficient (deriv χ) x * (wo 1).weakGrad x 1 := by
  dsimp only
  have h := oddExtension_congr_ae (graph_H2_nondivergence_of_variational hχ hc w wd hg heq)
  filter_upwards [h] with x hx
  rw [oddH2_negative_trace,hx,oddExtension_graph_equation,
    oddH2DerivativeWitnesses_one_zero,oddH2DerivativeWitnesses_one_one]

end RadialPower.ProjectedLinear
