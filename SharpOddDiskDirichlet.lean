import SharpDiskGeometry
import SharpPlaneDirichletReflection
import SharpNewtonHarmonicRemainder
import SharpOddNewtonSource
import SignedGreenBoundedDirichletC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine disk Dirichlet solution for supported odd Holder data. Its
remainder after subtracting the SAME Newton potential is analytic across the
diameter. The disk C4 certificate, actual weak equation, and odd zero trace
are all constructed rather than supplied as regularity hypotheses. -/
theorem supported_odd_disk_dirichlet {α : ℝ≥0} (hα : 0<α)
    (S R : ℝ) (hR : 0<R) :
    ∃ C : ℝ,0<C ∧ ∀ f : FlatHolderData α S,
      ∃ P N : E → ℝ,
        ContDiffOn ℝ 1 P (closedBall (0:E) R) ∧
        IsH01Poisson (ball (0:E) R)
          (oddReflection (fun z=>f.1 z) ∘ planeComplex) P ∧
        EqOn P (fun _=>0) (sphere (0:E) R) ∧
        (∀ x∈closedBall (0:E) R,x 1=0 → P x=0) ∧
        (∀ x∈closedBall (0:E) R,
          |P x|+‖fderivWithin ℝ P (closedBall (0:E) R) x‖≤C*‖f‖) ∧
        ContDiff ℝ 1 N ∧
        EqOn N (flatNewtonPotential f ∘ planeComplex) (closedBall (0:E) R) ∧
        AnalyticOnNhd ℝ (fun z : ℂ=>P (planeComplex.symm z)-N (planeComplex.symm z))
          (ball (0:ℂ) R) := by
  obtain ⟨C,hC,hD⟩ := bounded_forcing_dirichlet_C1 isOpen_ball isBounded_ball
    (actual_disk_C4_graph R hR)
  refine ⟨C,hC,?_⟩
  intro f
  let g : E → ℝ := oddReflection (fun z=>f.1 z) ∘ planeComplex
  obtain ⟨hi,hs,hb,_⟩ := supportedHolder_odd_source hα f
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have hg : Integrable g := hm.integrable_comp_of_integrable hi
  have hgb : ∀ x : E,|g x|≤‖f‖ := fun x=>hb (planeComplex x)
  obtain ⟨P,hP1,hP,hPz,hPb,_⟩ := hD g hg.aestronglyMeasurable.restrict
    ‖f‖ (norm_nonneg f) (Eventually.of_forall hgb)
  have hcl : closure (ball (0:E) R)=closedBall (0:E) R := closure_ball _ hR.ne'
  have hfr : frontier (ball (0:E) R)=sphere (0:E) R := frontier_ball _ hR.ne'
  rw [hcl] at hP1 hPb
  rw [hfr] at hPz
  have haxis := (disk_dirichlet_odd_of_complex_forcing hR
    (oddReflection_conj (fun z=>f.1 z)) hP hP1.continuousOn).2
  let T := |S|+R+1
  have hT : 0<T := by dsimp [T]; positivity
  have hRT : R<T := by dsimp [T]; linarith [abs_nonneg S]
  have hsupport : ∀ᵐ x ∂volume,x∉closedBall (0:E) T → g x=0 := by
    apply Eventually.of_forall
    intro x hx
    apply hs (planeComplex x)
    intro hin
    apply hx
    simp only [mem_closedBall,dist_zero_right,planeComplex.norm_map] at hin ⊢
    dsimp [T]
    linarith [le_abs_self S]
  obtain ⟨B,_hB,hNall⟩ := bounded_newtonPotential_C1_holder_extension hT
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨N,hN,he,_hNb,_hNh⟩ := hNall g hg hsupport ‖f‖ (norm_nonneg f)
    (Eventually.of_forall hgb)
  refine ⟨P,N,hP1,hP,hPz,haxis,hPb,hN,?_,?_⟩
  · intro x hx
    rw [he ((closedBall_subset_closedBall hRT.le) hx),plane_newtonPotential_eq_complex]
    have heq : g ∘ planeComplex.symm=oddReflection (fun z=>f.1 z) := by
      funext z
      simp only [g,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
    rw [heq]
    rfl
  · intro z hz
    apply newton_remainder_complex_analytic isOpen_ball isBounded_ball hT
      ((ball_subset_closedBall).trans (closedBall_subset_closedBall hRT.le)) hg hsupport hN he hP
      (hP1.mono ball_subset_closedBall)
    simpa only [mem_ball,dist_zero_right,planeComplex.symm.norm_map] using hz

end RadialPower.SharpSchauder
