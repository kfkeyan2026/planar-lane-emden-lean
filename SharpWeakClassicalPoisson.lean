import SharpHolderWeakInterior
import DifferentialGeometry.Analysis.Integration.Integral.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis
local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem compact_test_product_integrable {Ω : Set V} {f φ : V → ℝ}
    (hf : ContinuousOn f Ω) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x=>φ x*f x) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left φ f).trans (subset_tsupport φ))).mp
  exact (hφ.continuousOn.mul (hf.mono hs)).integrableOn_compact hc

/-- The actual distributional identity plus C2 in the open domain identifies
its genuine pointwise Laplacian, without imposing zero trace. -/
theorem C2_distributional_poisson_pointwise {Ω : Set V} (hΩ : IsOpen Ω)
    {u f : V → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hf : ContinuousOn f Ω)
    (hw : ∀ φ : V → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ y in Ω,u y*Laplacian.laplacian φ y)=-(∫ y in Ω,f y*φ y)) :
    EqOn (fun x=>-Laplacian.laplacian u x) f Ω := by
  have hLc : ContinuousOn (Laplacian.laplacian u) Ω := fun x hx =>
    ((hu x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_laplacian.continuousWithinAt
  have hc : ContinuousOn (fun x=>-Laplacian.laplacian u x-f x) Ω := hLc.neg.sub hf
  have hae : (fun x=>-Laplacian.laplacian u x-f x)=ᵐ[volume.restrict Ω] (fun _=>0) := by
    change ∀ᵐ x ∂volume.restrict Ω,-Laplacian.laplacian u x-f x=0
    rw [ae_restrict_iff' hΩ.measurableSet]
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact hc.locallyIntegrableOn hΩ.measurableSet
    · intro φ hφ hφc hφs
      have htest : DeGiorgi.IsSmoothTestOn Ω φ := ⟨hφ,hφc,hφs⟩
      have hφ2 : ContDiff ℝ 2 φ := hφ.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
      have hparts := integral_smul_laplacian_eq_integral_laplacian_smul
        (μ:=volume) hφ2 hφc (fun x hx => (hu x (hφs hx)).contDiffAt (hΩ.mem_nhds (hφs hx)))
      have hzero (x : V) (hx : x∉Ω) : φ x=0 :=
        image_eq_zero_of_notMem_tsupport (fun ht=>hx (hφs ht))
      have hLzero (x : V) (hx : x∉Ω) : Laplacian.laplacian φ x=0 :=
        image_eq_zero_of_notMem_tsupport (fun ht=>hx (hφs (tsupport_laplacian_subset φ ht)))
      have hleft : (∫ x in Ω,u x*Laplacian.laplacian φ x)=
          ∫ x,u x*Laplacian.laplacian φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [hLzero x hx,mul_zero])
      have hright : (∫ x in Ω,f x*φ x)=∫ x,f x*φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [hzero x hx,mul_zero])
      have hdist := hw φ htest
      rw [hleft,hright] at hdist
      simp only [smul_eq_mul,mul_comm (φ _),mul_comm (Laplacian.laplacian φ _)] at hparts
      have hiL := compact_test_product_integrable hLc.neg hφ.continuous hφc hφs
      change Integrable (fun x=>φ x*(-Laplacian.laplacian u x)) at hiL
      have hiR := compact_test_product_integrable hf hφ.continuous hφc hφs
      simp only [smul_eq_mul,mul_sub]
      rw [integral_sub hiL hiR]
      simp_rw [mul_neg,integral_neg]
      rw [show (∫ x,φ x*Laplacian.laplacian u x)=-(∫ x,f x*φ x) from
        by simpa only [mul_comm (φ _)] using hparts.trans hdist]
      simp only [neg_neg,mul_comm (φ _),sub_self]
  have he := Measure.eqOn_open_of_ae_eq hae hΩ hc continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (he hx)

end RadialPower.SharpSchauder
