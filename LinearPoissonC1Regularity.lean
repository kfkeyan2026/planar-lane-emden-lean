import LinearWeakPoissonDistribution
import ProjectionClassicalPointwisePoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A true C1 weak Dirichlet solution with C1 forcing is genuinely C2 in
the interior. No second derivatives of the forcing are required. -/
theorem isH01Poisson_C1_interior_C2 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : IsH01Poisson Ω f u) (huc : ContDiffOn ℝ 1 u Ω)
    (hfc : ContDiffOn ℝ 1 f Ω) : ContDiffOn ℝ 2 u Ω := by
  intro x hx
  obtain ⟨r,hr,hrΩ,g,hg,hgu⟩ := local_contDiff_extension hΩ huc hx
  obtain ⟨s,hs,hsΩ,N,hN,hNf⟩ := local_C1_poisson_particular hΩ hfc hx
  let B : Set E := ball x (min r s)
  have hB : IsOpen B := isOpen_ball
  have hbB : Bornology.IsBounded B := isBounded_ball
  have hBr : B⊆ball x r := ball_subset_ball (min_le_left _ _)
  have hBs : B⊆ball x s := ball_subset_ball (min_le_right _ _)
  have hBΩ : B⊆Ω := hBr.trans hrΩ
  have hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ⊆B → (∫ y in B,(g y-N y)*Laplacian.laplacian φ y)=0 := by
    intro φ hφ hφc hφs
    have htest : DeGiorgi.IsSmoothTestOn B φ := ⟨hφ,hφc,hφs⟩
    have htestΩ : DeGiorgi.IsSmoothTestOn Ω φ := ⟨hφ,hφc,hφs.trans hBΩ⟩
    have hLzero (y : E) (hy : y∉B) : Laplacian.laplacian φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy
        (hφs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
    have hzero (y : E) (hy : y∉B) : φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hφs h))
    have hdist := isH01Poisson_distribution hΩ hb hu htestΩ
    have hLu : (∫ y in Ω,u y*Laplacian.laplacian φ y) =
        ∫ y in B,u y*Laplacian.laplacian φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hLzero y (fun hz => hy (hBΩ hz)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hLzero y hy,mul_zero])]
    have hRf : (∫ y in Ω,f y*φ y) = ∫ y in B,f y*φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hzero y (fun hz => hy (hBΩ hz)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hzero y hy,mul_zero])]
    have hgdist : (∫ y in B,g y*Laplacian.laplacian φ y)=-(∫ y in B,f y*φ y) := by
      rw [hLu,hRf] at hdist
      convert hdist using 1
      apply setIntegral_congr_fun hB.measurableSet
      intro y hy
      dsimp only
      rw [hgu (hBr hy)]
    let wN := contDiffWitness hB hbB (hN.of_le (by norm_num))
    have hNd := weak_witness_laplacian_distribution hB hbB wN htest
    have hNclass := witness_laplacian_test hB hbB hN wN htest
    have hNr : (∫ y in B,(-Laplacian.laplacian N y)*φ y)=∫ y in B,f y*φ y := by
      apply setIntegral_congr_fun hB.measurableSet
      intro y hy
      exact congrArg (fun a : ℝ => a*φ y) (hNf (hBs hy))
    have hNc : (∫ y in B,N y*Laplacian.laplacian φ y)=-(∫ y in B,f y*φ y) := by
      rw [hNr] at hNclass
      linarith
    have hLc : Continuous (Laplacian.laplacian φ) := continuous_iff_continuousAt.mpr
      (fun y => ((hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)).contDiffAt).continuousAt_laplacian)
    have hiL := continuous_memLp_two_bounded hB hbB hLc
    have hig := (continuous_memLp_two_bounded hB hbB hg.continuous).integrable_mul hiL
    have hiN := (continuous_memLp_two_bounded hB hbB hN.continuous).integrable_mul hiL
    change IntegrableOn (fun y => g y*Laplacian.laplacian φ y) B at hig
    change IntegrableOn (fun y => N y*Laplacian.laplacian φ y) B at hiN
    simp_rw [sub_mul]
    rw [integral_sub hig hiN,hgdist,hNc,sub_self]
  have hC2 := continuous_weak_harmonic_contDiffAt hB (hg.continuous.sub hN.continuous)
    hweak (mem_ball_self (lt_min hr hs))
  have hg2 : ContDiffAt ℝ 2 g x := by
    have hh := hC2.add hN.contDiffAt
    simpa only [Pi.sub_apply,sub_add_cancel] using hh
  apply (hg2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  exact (hgu hy).symm

theorem isH01Poisson_C1_interior_classical {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : IsH01Poisson Ω f u) (huc : ContDiffOn ℝ 1 u Ω)
    (hfc : ContDiffOn ℝ 1 f Ω) :
    ContDiffOn ℝ 2 u Ω ∧ ∀ x∈Ω,-Laplacian.laplacian u x=f x := by
  have hh := isH01Poisson_C1_interior_C2 hΩ hb hu huc hfc
  exact ⟨hh,fun x hx => (poisson_pointwise_of_C2_representative hΩ hfc.continuousOn
    hu hh EventuallyEq.rfl x hx).1⟩

/-- The linear coupled equation bootstraps actual C1 representatives to C2
when its actual coefficients and additive sources are C1. -/
theorem coupled_C1_poisson_interior_classical {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u v A B F G : E → ℝ}
    (hu : IsH01Poisson Ω (fun x => A x*v x+F x) u)
    (hv : IsH01Poisson Ω (fun x => B x*u x+G x) v)
    (huc : ContDiffOn ℝ 1 u Ω) (hvc : ContDiffOn ℝ 1 v Ω)
    (hA : ContDiffOn ℝ 1 A Ω) (hB : ContDiffOn ℝ 1 B Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) :
    ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      ∀ x∈Ω, -Laplacian.laplacian u x=A x*v x+F x ∧
        -Laplacian.laplacian v x=B x*u x+G x := by
  obtain ⟨hu2,hue⟩ := isH01Poisson_C1_interior_classical hΩ hb hu huc ((hA.mul hvc).add hF)
  obtain ⟨hv2,hve⟩ := isH01Poisson_C1_interior_classical hΩ hb hv hvc ((hB.mul huc).add hG)
  exact ⟨hu2,hv2,fun x hx => ⟨hue x hx,hve x hx⟩⟩

end RadialPower.ProjectedLinear
