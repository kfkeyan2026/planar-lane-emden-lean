import PaperRiemannDerivativeExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PlanarArxiv.Conformal
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry

/-- Actual C1 closed representatives and nonvanishing derivative extensions,
with the literal within derivatives on both closed domains. -/
structure RegularRiemannMap (Ω : Set ℂ) extends ClosedRiemannMap Ω where
  derivative : ℂ → ℂ
  inverseDerivative : ℂ → ℂ
  derivative_continuous : ContinuousOn derivative (closedBall 0 1)
  inverseDerivative_continuous : ContinuousOn inverseDerivative (closure Ω)
  derivative_ne_zero : ∀ z ∈ closedBall (0 : ℂ) 1, derivative z≠0
  inverseDerivative_ne_zero : ∀ x ∈ closure Ω, inverseDerivative x≠0
  derivative_eq : ∀ z ∈ ball (0 : ℂ) 1, derivative z=deriv forward z
  inverseDerivative_eq : ∀ x ∈ Ω, inverseDerivative x=deriv inverse x
  derivative_inverse_eq : ∀ x ∈ closure Ω,
    derivative (inverse x)=(inverseDerivative x)⁻¹
  forward_C1 : ContDiffOn ℝ 1 forward (closedBall 0 1)
  inverse_C1 : ContDiffOn ℝ 1 inverse (closure Ω)
  forward_hasFDeriv : ∀ z ∈ closedBall (0 : ℂ) 1,
    HasFDerivWithinAt forward (derivative z • (1 : ℂ →L[ℝ] ℂ)) (closedBall 0 1) z
  inverse_hasFDeriv : ∀ x ∈ closure Ω,
    HasFDerivWithinAt inverse (inverseDerivative x • (1 : ℂ →L[ℝ] ℂ)) (closure Ω) x

/-- The original bounded simply connected C2 domain supplies the full
nonvanishing C1 boundary extension, derived from the logarithmic modulus. -/
theorem original_regular_riemann_map (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (hs : IsSimplyConnected D.region) :
    Nonempty (RegularRiemannMap (Perron.domain D hg).region) := by
  obtain ⟨R⟩ := original_closed_riemann_map D hg hs
  obtain ⟨k,hkc,hki,hkn⟩ := original_inverse_derivative_extension D hg R
  let Ω := (Perron.domain D hg).region
  have hu : UniqueDiffOn ℝ (closure Ω) := by
    change UniqueDiffOn ℝ (closure (J.toHomeomorph ⁻¹' D.region))
    rw [←J.toHomeomorph.preimage_closure]
    exact J.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
      (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg)
  have hFmap : MapsTo R.forward (closedBall 0 1) (closure Ω) := by
    intro z hz
    rw [←R.forward_image]
    exact mem_image_of_mem _ hz
  have hGmap : MapsTo R.inverse (closure Ω) (closedBall 0 1) := by
    intro x hx
    rw [←R.inverse_image]
    exact mem_image_of_mem _ hx
  let d : ℂ → ℂ := fun z => (k (R.forward z))⁻¹
  have hdc : ContinuousOn d (closedBall 0 1) :=
    (hkc.comp R.lipschitz.continuous.continuousOn hFmap).inv₀ (fun z hz => hkn _ (hFmap hz))
  have hdn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : d z≠0 :=
    inv_ne_zero (hkn _ (hFmap hz))
  have hdi (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : deriv R.forward z=d z := by
    have hFz : R.forward z ∈ Ω := by
      rw [←R.forward_eq hz]
      have hzs : z ∈ R.e.source := by simpa only [R.source_eq] using hz
      simpa only [R.target_eq] using R.e.map_source hzs
    have he := R.inverse_derivative_product hFz
    rw [R.left_inverse z (ball_subset_closedBall hz),←hki _ hFz] at he
    dsimp [d]
    exact (mul_eq_one_iff_eq_inv₀ (hkn _ (subset_closure hFz))).mp he
  have hF := holomorphic_disk_closed_C1
    (fun z hz => (R.forward_analyticAt hz).differentiableAt.differentiableWithinAt)
    R.lipschitz.continuous.continuousOn hdc hdi
  have hG := closed_inverse_C1 hu R.inverse_lipschitz.continuous.continuousOn hGmap
    R.right_inverse hdc hdn hF.2
  have hGderiv (x : ℂ) (hx : x ∈ closure Ω) :
      HasFDerivWithinAt R.inverse (k x • (1 : ℂ →L[ℝ] ℂ)) (closure Ω) x := by
    simpa only [d,R.right_inverse x hx,inv_inv] using hG.2 x hx
  exact ⟨{ toClosedRiemannMap := R
           derivative := d
           inverseDerivative := k
           derivative_continuous := hdc
           inverseDerivative_continuous := hkc
           derivative_ne_zero := hdn
           inverseDerivative_ne_zero := hkn
           derivative_eq := fun z hz => (hdi z hz).symm
           inverseDerivative_eq := hki
           derivative_inverse_eq := fun x hx => by simp only [d,R.right_inverse x hx]
           forward_C1 := hF.1
           inverse_C1 := hG.1
           forward_hasFDeriv := hF.2
           inverse_hasFDeriv := hGderiv }⟩

end PlanarArxiv.Conformal
