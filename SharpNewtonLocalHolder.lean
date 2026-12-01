import SharpWeakClassicalPoisson
import SignedGreenNewtonVariational

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A C1 extension of the actual bounded-density Newton integral has genuine
C2 regularity and its genuine Poisson equation wherever its source is Holder. -/
theorem newton_extension_holder_interior {Ω : Set V} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R)
    {g N : V → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume,y∉closedBall 0 R → g y=0)
    (hN : ContDiff ℝ 1 N) (he : EqOn N (newtonPotential g) (closedBall 0 R))
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderOnWith K α g Ω) :
    ContDiffOn ℝ 2 N Ω ∧ EqOn (fun x=>-Laplacian.laplacian N x) g Ω := by
  have hw : ∀ φ : V → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ y in Ω,N y*Laplacian.laplacian φ y)=-(∫ y in Ω,g y*φ y) := by
    intro φ hφ
    have ht := (newton_extension_laplacian_test hR hg hs hN he
      (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) hφ.2.1
      (hφ.2.2.trans hΩR)).2.2
    have hleft : (∫ x in Ω,N x*Laplacian.laplacian φ x)=
        ∫ x,N x*Laplacian.laplacian φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
        rw [image_eq_zero_of_notMem_tsupport
          (fun ht=>hx (hφ.2.2 (tsupport_laplacian_subset φ ht))),mul_zero])
    have hright : (∫ x in Ω,g x*φ x)=∫ x,g x*φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
        rw [image_eq_zero_of_notMem_tsupport (fun ht=>hx (hφ.2.2 ht)),mul_zero])
    rwa [hleft,hright]
  have hC2 := C1_weak_poisson_holder_interior_C2 hΩ hw hN.contDiffOn hα hα1 hf
  exact ⟨hC2,C2_distributional_poisson_pointwise hΩ hC2 (hf.continuousOn hα) hw⟩

end RadialPower.SharpSchauder
