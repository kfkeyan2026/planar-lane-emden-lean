import SharpHolderPoissonInterior
import LinearWeakHarmonicPointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder
open ProjectedLinear SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original continuous distributional solution becomes genuinely C2
inside the domain for Holder data. No H01 or classical derivative is assumed. -/
theorem continuous_holder_distribution_classical {Ω : Set E} (hΩ : IsOpen Ω)
    {u f : E → ℝ} (hu : Continuous u) {α K : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderOnWith K α f Ω)
    (hdist : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ y in Ω,u y*Laplacian.laplacian φ y)=-(∫ y in Ω,f y*φ y)) :
    ∀ x ∈ Ω, ContDiffAt ℝ 2 u x ∧ -Laplacian.laplacian u x=f x := by
  intro x hx
  obtain ⟨r,hr,hrΩ,N,hN,hNf⟩ := local_holder_poisson_particular hΩ hα hα1 hf hx
  let B := ball x r
  have hB : IsOpen B := isOpen_ball
  have hbB : Bornology.IsBounded B := isBounded_ball
  have hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B → (∫ y in B,(u y-N y)*Laplacian.laplacian φ y)=0 := by
    intro φ hφ hφc hφs
    have htest : DeGiorgi.IsSmoothTestOn B φ := ⟨hφ,hφc,hφs⟩
    have hLzero (y : E) (hy : y ∉ B) : Laplacian.laplacian φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy
        (hφs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
    have hzero (y : E) (hy : y ∉ B) : φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hφs h))
    have hLu : (∫ y in Ω,u y*Laplacian.laplacian φ y)=
        ∫ y in B,u y*Laplacian.laplacian φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hLzero y (fun hz => hy (hrΩ hz)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hLzero y hy,mul_zero])]
    have hRf : (∫ y in Ω,f y*φ y)=∫ y in B,f y*φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hzero y (fun hz => hy (hrΩ hz)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hzero y hy,mul_zero])]
    have hud := hdist φ hφ hφc (hφs.trans hrΩ)
    rw [hLu,hRf] at hud
    let wN := contDiffWitness hB hbB (hN.of_le (by norm_num))
    have hNd := weak_witness_laplacian_distribution hB hbB wN htest
    have hNclass := witness_laplacian_test hB hbB hN wN htest
    have hNr : (∫ y in B,(-Laplacian.laplacian N y)*φ y)=∫ y in B,f y*φ y := by
      apply setIntegral_congr_fun hB.measurableSet
      intro y hy
      exact congrArg (fun a : ℝ => a*φ y) (hNf hy)
    have hNc : (∫ y in B,N y*Laplacian.laplacian φ y)=-(∫ y in B,f y*φ y) := by
      rw [hNr] at hNclass
      linarith
    have hLc : Continuous (Laplacian.laplacian φ) := continuous_iff_continuousAt.mpr
      (fun y => ((hφ.of_le (by norm_cast : (2:ℕ∞ω) ≤ ∞)).contDiffAt).continuousAt_laplacian)
    have hiL := continuous_memLp_two_bounded hB hbB hLc
    have hiu := (continuous_memLp_two_bounded hB hbB hu).integrable_mul hiL
    have hiN := (continuous_memLp_two_bounded hB hbB hN.continuous).integrable_mul hiL
    change IntegrableOn (fun y => u y*Laplacian.laplacian φ y) B at hiu
    change IntegrableOn (fun y => N y*Laplacian.laplacian φ y) B at hiN
    simp_rw [sub_mul]
    rw [integral_sub hiu hiN,hud,hNc,sub_self]
  have hh := continuous_weak_harmonicAt hB (hu.sub hN.continuous) hweak (mem_ball_self hr)
  have hux : ContDiffAt ℝ 2 u x := by
    simpa only [Pi.sub_apply,sub_add_cancel] using hh.1.add hN.contDiffAt
  refine ⟨hux,?_⟩
  have hΔ := hh.2.self_of_nhds
  rw [hux.laplacian_sub hN.contDiffAt] at hΔ
  have hNx := hNf (mem_ball_self hr)
  change -Laplacian.laplacian N x=f x at hNx
  simp only [Pi.zero_apply] at hΔ
  linarith

end PlanarArxiv.SchauderBridge
