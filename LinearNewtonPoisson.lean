import LinearNewtonC2
import SignedGreenNewtonVariational
import ProjectionClassicalLocalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Smooth test equations identify the actual classical Laplacian without a
zero-trace premise on the particular solution. -/
theorem classical_poisson_of_smooth_tests {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f)
    (hw : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪(contDiffWitness hΩ hb (hu.of_le (by norm_num))).weakGrad x,
        DeGiorgi.smoothGradField φ x⟫_ℝ) = ∫ x in Ω,f x*φ x) :
    EqOn (fun x => -Laplacian.laplacian u x) f Ω := by
  have hLc : Continuous (Laplacian.laplacian u) :=
    continuous_iff_continuousAt.mpr (fun _ => hu.contDiffAt.continuousAt_laplacian)
  have hc : Continuous (fun x => -Laplacian.laplacian u x-f x) := hLc.neg.sub hf
  have hae : (fun x => -Laplacian.laplacian u x-f x) =ᵐ[volume.restrict Ω] (fun _ => 0) := by
    change ∀ᵐ x ∂volume.restrict Ω,-Laplacian.laplacian u x-f x=0
    rw [ae_restrict_iff' hΩ.measurableSet]
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact hc.continuousOn.locallyIntegrableOn hΩ.measurableSet
    · intro φ hφ hφc hφs
      have ht : DeGiorgi.IsSmoothTestOn Ω φ := ⟨hφ,hφc,hφs⟩
      have he := (witness_laplacian_test hΩ hb hu
        (contDiffWitness hΩ hb (hu.of_le (by norm_num))) ht).symm.trans (hw φ ht)
      have hiL : IntegrableOn (fun x => (-Laplacian.laplacian u x)*φ x) Ω :=
        ((hLc.neg.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left).integrableOn
      have hiR : IntegrableOn (fun x => f x*φ x) Ω :=
        ((hf.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left).integrableOn
      have hz : ∀ x,x∉Ω → φ x • (-Laplacian.laplacian u x-f x)=0 := by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hφs hh)),zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hz]
      simp_rw [smul_eq_mul,mul_sub,mul_comm (φ _)]
      rw [integral_sub hiL hiR,he,sub_self]
  have he := Measure.eqOn_open_of_ae_eq hae hΩ hc.continuousOn continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (he hx)

/-- The literal Newton integral of compact C1 forcing has the actual
pointwise negative Laplacian equal to that forcing, everywhere. -/
theorem compact_C1_newtonPotential_poisson {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) (x : E) :
    -Laplacian.laplacian (newtonPotential g) x=g x := by
  have hN := compact_C1_newtonPotential_contDiff hg hcg
  obtain ⟨R,hR,hs⟩ := hcg.isCompact.isBounded.subset_closedBall_lt (‖x‖+1) (0:E)
  have hR0 : 0<R := by linarith [norm_nonneg x]
  have hsup : ∀ᵐ y ∂volume,y∉closedBall (0:E) R → g y=0 :=
    ae_of_all _ (fun y hy => image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht)))
  have hpoint := classical_poisson_of_smooth_tests isOpen_ball isBounded_ball hN hg.continuous
    (fun φ hφ => newton_extension_smooth_test isOpen_ball isBounded_ball hR0
      ball_subset_closedBall (hg.continuous.integrable_of_hasCompactSupport hcg) hsup
      (hN.of_le (by norm_num)) (fun _ _ => rfl)
      (contDiffWitness isOpen_ball isBounded_ball (hN.of_le (by norm_num))) hφ)
  apply hpoint
  simp only [mem_ball,dist_zero_right]
  linarith [norm_nonneg x]

end RadialPower.ProjectedLinear
