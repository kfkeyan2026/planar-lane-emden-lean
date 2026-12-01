import LinearSliceHilbertL2Multiplier
import LinearRotatedSliceHilbert

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
open SmoothLp
local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

def planeComplexRotationLp (θ : ℝ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (planeRotation θ) (planeRotation_measurePreserving θ)

theorem planeComplexRotationLp_coeFn (θ : ℝ) (f : Lp ℂ 2 μ) :
    (planeComplexRotationLp θ f:P→ℂ) =ᵐ[μ] fun x => f (planeRotation θ x) :=
  Lp.coeFn_compMeasurePreserving f (planeRotation_measurePreserving θ)

theorem planeOfRealL2_rotation (θ : ℝ) (f : Lp ℝ 2 μ) :
    planeOfRealL2 (planeRotationLp 2 θ f) = planeComplexRotationLp θ (planeOfRealL2 f) := by
  apply Lp.ext
  filter_upwards [planeOfRealL2_coeFn (planeRotationLp 2 θ f),
    planeRotationLp_coeFn 2 θ f,planeComplexRotationLp_coeFn θ (planeOfRealL2 f),
    (planeRotation_measurePreserving θ).quasiMeasurePreserving.ae_eq_comp (planeOfRealL2_coeFn f)]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  exact h₄.symm

/-- Genuine Fourier rotation covariance on all real L2 data, obtained by
 continuity from actual compact smooth Fourier integrals. -/
theorem planeFourierL2_real_rotation (θ : ℝ) (f : Lp ℝ 2 μ) :
    planeFourierL2 (planeOfRealL2 (planeRotationLp 2 θ f)) =
      planeComplexRotationLp θ (planeFourierL2 (planeOfRealL2 f)) := by
  apply DenseRange.induction_on (p := fun f : Lp ℝ 2 μ =>
    planeFourierL2 (planeOfRealL2 (planeRotationLp 2 θ f)) =
      planeComplexRotationLp θ (planeFourierL2 (planeOfRealL2 f)))
    (compactSmoothToLp_denseRange μ 2 (by norm_num)) f
  · exact isClosed_eq
      (planeFourierL2.continuous.comp (planeOfRealL2.continuous.comp (planeRotationLp 2 θ).continuous))
      ((planeComplexRotationLp θ).continuous.comp (planeFourierL2.continuous.comp planeOfRealL2.continuous))
  · intro g
    let u : P → ℂ := fun x => ((g:P→ℝ) x : ℂ)
    have hu : Integrable u μ := (g.property.2.continuous.integrable_of_hasCompactSupport g.property.1).ofReal
    have hur : Integrable (fun x => u (planeRotation θ x)) μ :=
      (planeRotation_measurePreserving θ).integrable_comp_of_integrable hu
    have hsrc : (planeOfRealL2 (compactSmoothToLp μ 2 g):P→ℂ) =ᵐ[μ] u := by
      filter_upwards [planeOfRealL2_coeFn (compactSmoothToLp μ 2 g),compactSmoothToLp_coeFn μ 2 g]
        with x h₁ h₂
      rw [h₁,h₂]
    have hr : (planeOfRealL2 (planeRotationLp 2 θ (compactSmoothToLp μ 2 g)):P→ℂ)
        =ᵐ[μ] fun x => u (planeRotation θ x) := by
      rw [planeOfRealL2_rotation]
      exact (planeComplexRotationLp_coeFn θ _).trans
        ((planeRotation_measurePreserving θ).quasiMeasurePreserving.ae_eq_comp hsrc)
    apply Lp.ext
    filter_upwards [planeFourierL2_coeFn_of_ae hur hr,
      planeComplexRotationLp_coeFn θ (planeFourierL2 (planeOfRealL2 (compactSmoothToLp μ 2 g))),
      (planeRotation_measurePreserving θ).quasiMeasurePreserving.ae_eq_comp
        (planeFourierL2_coeFn_of_ae hu hsrc)] with ξ h₁ h₂ h₃
    dsimp only [Function.comp_def] at h₃
    rw [h₁,h₂,h₃]
    exact actualPlaneFourier_rotate θ u ξ

/-- The actual rotated Hilbert transform has its precise directional
 sign multiplier on all L2 data, with no slice-mass condition. -/
theorem rotatedSliceHilbertL2_fourier_multiplier (θ : ℝ) (f : Lp ℝ 2 μ) :
    (planeFourierL2 (planeOfRealL2 (rotatedSliceHilbertLp 1 (by omega) θ f)):P→ℂ) =ᵐ[μ]
      fun ξ => (Complex.I * (Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ):ℂ)) *
        planeFourierL2 (planeOfRealL2 f) ξ := by
  change (planeFourierL2 (planeOfRealL2 (planeRotationLp 2 (-θ)
    (sliceHilbertLp 1 (by omega) (planeRotationLp 2 θ f)))):P→ℂ) =ᵐ[μ] _
  rw [planeFourierL2_real_rotation,sliceHilbertL2_fourier_multiplier,planeFourierL2_real_rotation]
  have hm := (planeRotation_measurePreserving (-θ)).quasiMeasurePreserving.ae_eq_comp
    (planeHilbertFrequencyMultiplier_coeFn
      (planeComplexRotationLp θ (planeFourierL2 (planeOfRealL2 f))))
  have hr := (planeRotation_measurePreserving (-θ)).quasiMeasurePreserving.ae_eq_comp
    (planeComplexRotationLp_coeFn θ (planeFourierL2 (planeOfRealL2 f)))
  filter_upwards [planeComplexRotationLp_coeFn (-θ) _,hm,hr] with ξ h₁ h₂ h₃
  dsimp only [Function.comp_def] at h₂ h₃
  rw [h₁,h₂,h₃,planeRotation_apply_neg,planeHilbertSymbol_eq_sign]
  have hc : (planeRotation (-θ) ξ).2 = -ξ.1*Real.sin θ+ξ.2*Real.cos θ := by
    simp only [planeRotation,Real.sin_neg,Real.cos_neg]
    ring
  rw [hc]

end RadialPower.ProjectedLinear
