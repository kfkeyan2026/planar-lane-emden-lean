import ProjectionClassicalLocalPoisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionWeak
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The same genuine C2 representative of the original all-H01 solution
satisfies the actual pointwise Poisson equation at every interior point. -/
theorem poisson_pointwise_of_C2_representative {Ω : Set V} (hΩ : IsOpen Ω)
    {f P v : V → ℝ} (hf : ContinuousOn f Ω) (hP : IsH01Poisson Ω f P)
    (hv : ContDiffOn ℝ 2 v Ω) (ha : P =ᵐ[volume.restrict Ω] v) :
    ∀ x ∈ Ω, -Laplacian.laplacian v x=f x ∧
      -(∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1))=f x := by
  intro x hx
  obtain ⟨r,hr,hball,g,hg,he⟩ := local_contDiff_extension hΩ hv hx
  have hPv : P =ᵐ[volume.restrict (ball x r)] v :=
    ae_restrict_of_ae_restrict_of_subset hball ha
  have hPg : P =ᵐ[volume.restrict (ball x r)] g :=
    hPv.trans (he.aeEq_restrict measurableSet_ball).symm
  have hpoint := poisson_eq_laplacian_of_local_ae hΩ isOpen_ball isBounded_ball hball hf hP hg hPg
    (mem_ball_self hr)
  change -Laplacian.laplacian g x=f x at hpoint
  have hge : g =ᶠ[𝓝 x] v := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hLg : Laplacian.laplacian g x=Laplacian.laplacian v x :=
    (laplacian_congr_nhds hge).eq_of_nhds
  have hvx := (hv x hx).contDiffAt (hΩ.mem_nhds hx)
  refine ⟨by rwa [hLg] at hpoint,?_⟩
  rw [← laplacian_eq_coordinate_sum hvx]
  rwa [hLg] at hpoint

/-- The true global representative is a classical Dirichlet Poisson solution:
same function a.e., C2 on the actual closed domain, zero on its true boundary,
and the actual pointwise Laplacian on its interior. -/
theorem finite_C4_classical_Dirichlet_solution {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f P : V → ℝ} (hf : ContDiff ℝ 2 f) (hP : IsH01Poisson Ω f P) :
    ∃ v : V → ℝ, ContDiffOn ℝ 2 v (closure Ω) ∧
      (v =ᵐ[volume.restrict Ω] P) ∧ EqOn v (fun _ => 0) (frontier Ω) ∧
      ∀ x ∈ Ω, -Laplacian.laplacian v x=f x := by
  obtain ⟨v,hv,ha,hz⟩ := finite_C4_closed_domain_classical hΩ hΩb hgraph hf hP
  exact ⟨v,hv,ha,hz,fun x hx =>
    (poisson_pointwise_of_C2_representative hΩ hf.continuous.continuousOn hP
      (hv.mono subset_closure) ha.symm x hx).1⟩

/-- Continuous representatives of the same weak solution are genuinely equal
throughout the closed domain, including the actual boundary. -/
theorem continuous_weak_representatives_unique_on_closure {Ω : Set V} (hΩ : IsOpen Ω)
    {P u v : V → ℝ} (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (ha : u =ᵐ[volume.restrict Ω] P) (hb : v =ᵐ[volume.restrict Ω] P) :
    EqOn u v (closure Ω) := by
  have hi := Measure.eqOn_open_of_ae_eq (ha.trans hb.symm) hΩ
    (hu.mono subset_closure) (hv.mono subset_closure)
  exact hi.of_subset_closure hu hv subset_closure Subset.rfl

/-- Zero forcing yields genuine harmonicity in a neighborhood of every
interior point, with the real Laplacian vanishing there. -/
theorem harmonic_of_C2_weak_representative {Ω : Set V} (hΩ : IsOpen Ω)
    {P v : V → ℝ} (hP : IsH01Poisson Ω (fun _ => 0) P)
    (hv : ContDiffOn ℝ 2 v Ω) (ha : P =ᵐ[volume.restrict Ω] v) :
    HarmonicOnNhd v Ω := by
  intro x hx
  refine ⟨(hv x hx).contDiffAt (hΩ.mem_nhds hx),?_⟩
  filter_upwards [hΩ.mem_nhds hx] with y hy
  have hh := (poisson_pointwise_of_C2_representative hΩ continuousOn_const hP hv ha y hy).1
  exact neg_eq_zero.mp hh

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
