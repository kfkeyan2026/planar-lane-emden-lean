import PaperConstructionLiftingNorm

/-! Port of R56 MatchingGreenParameterDifferential to the actual original-C2 Perron harmonic lift.
The R56 boundary Taylor and finite-dimensional linear proofs are retained;
no domain Schauder or higher boundary regularity assumption is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.MatchingGreen PlanarPDE.NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {Ω : Set V} [CompactSpace (closure Ω)]

/-- The actual finite-dimensional directional lifting extends to an actual
continuous linear map valued in continuous functions on the closed domain. -/
def liftingDifferential (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) (D : P →ₗ[ℝ] liftingData) :
    P →L[ℝ] C(closure Ω, ℝ) :=
  (liftingMap hΩ hΩb hgraph |>.comp D).toContinuousLinearMap

/-- A genuine boundary Taylor remainder proves actual differentiation of the
constructed harmonic extension in the Banach space C(closure Omega). -/
theorem hasFDerivAt_lifting_of_boundary_quadratic
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (f : P → liftingData) (D : P →ₗ[ℝ] liftingData) (p : P)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ h in 𝓝 (0 : P), ∀ x ∈ frontier Ω,
      ‖((f (p+h)-f p-D h : liftingData) : V → ℝ) x‖ ≤ C*‖h‖^2) :
    HasFDerivAt (fun q => liftingMap hΩ hΩb hgraph (f q))
      (liftingDifferential hΩ hΩb hgraph D) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have ht : Tendsto (fun h : P => C*‖h‖) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun h : P => C*‖h‖) := continuous_const.mul continuous_norm
    simpa only [norm_zero,mul_zero] using hh.tendsto (0 : P)
  filter_upwards [hb,ht.eventually (Iio_mem_nhds hc)] with h hh hsmall
  have hnorm := liftingMap_boundary_norm hΩ hΩb hgraph
    (f (p+h)-f p-D h) (C*‖h‖^2) (mul_nonneg hC (sq_nonneg _)) hh
  have he : liftingMap hΩ hΩb hgraph (f (p+h)-f p-D h) =
      liftingMap hΩ hΩb hgraph (f (p+h))-liftingMap hΩ hΩb hgraph (f p)-
        liftingDifferential hΩ hΩb hgraph D h := by
    simp only [map_sub]
    rfl
  rw [he] at hnorm
  exact hnorm.trans ((show C*‖h‖^2=(C*‖h‖)*‖h‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg h)))

end PlanarArxiv.Construction
