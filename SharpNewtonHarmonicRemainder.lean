import SharpNewtonLocalHolder
import LinearWeakHarmonicPointwise
import Mathlib.Analysis.Complex.Harmonic.Analytic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectedLinear ProjectionWeak DifferentialGeometry.Analysis
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Local C1 suffices for genuine Weyl regularity. No global continuity of
the arbitrary representative outside the domain is required. -/
theorem C1_weak_harmonicOnNhd {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω)
    (hw : ∀ φ : E → ℝ,DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ y in Ω,u y*Laplacian.laplacian φ y)=0) : HarmonicOnNhd u Ω := by
  intro x hx
  obtain ⟨r,hr,hrΩ,g,hg,he⟩ := local_contDiff_extension hΩ hu hx
  have hweak : ∀ φ : E → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ⊆ball x r → (∫ y in ball x r,g y*Laplacian.laplacian φ y)=0 := by
    intro φ hφ hc hs
    have hLzero (y : E) (hy : y∉ball x r) : Laplacian.laplacian φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun ht=>hy (hs (tsupport_laplacian_subset φ ht)))
    have ht := hw φ ⟨hφ,hc,hs.trans hrΩ⟩
    have hrestrict : (∫ y in Ω,u y*Laplacian.laplacian φ y)=
        ∫ y in ball x r,u y*Laplacian.laplacian φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy=>by rw [hLzero y (fun h=>hy (hrΩ h)),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy=>by rw [hLzero y hy,mul_zero])]
    rw [hrestrict] at ht
    convert ht using 1
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro y hy
    dsimp only
    rw [he hy]
  have hh := continuous_weak_harmonicAt isOpen_ball hg.continuous hweak (mem_ball_self hr)
  apply (harmonicAt_congr_nhds ?_).mp hh
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  exact he hy

/-- The true Dirichlet solution minus the SAME bounded-density Newton
integral is harmonic throughout the open domain, even across a jump of the
forcing. This will compare odd Dirichlet solutions with the flat Newton
operator across the symmetry axis. -/
theorem newton_remainder_harmonic {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R)
    {g u N : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume,y∉closedBall (0:E) R → g y=0)
    (hN : ContDiff ℝ 1 N) (he : EqOn N (newtonPotential g) (closedBall 0 R))
    (hP : IsH01Poisson Ω g u) (hu : ContDiffOn ℝ 1 u Ω) :
    HarmonicOnNhd (fun x=>u x-N x) Ω := by
  apply C1_weak_harmonicOnNhd hΩ (hu.sub hN.contDiffOn)
  intro φ hφ
  have huD := isH01Poisson_distribution hΩ hb hP hφ
  have hND := (newton_extension_laplacian_test hR hg hs hN he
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
  rw [←hleft,←hright] at hND
  have hLc : Continuous (Laplacian.laplacian φ) := continuous_iff_continuousAt.mpr
    (fun y=>((hφ.1.of_le (by norm_cast : (2:ℕ∞ω)≤∞)).contDiffAt).continuousAt_laplacian)
  have hL := continuous_memLp_two_bounded hΩ hb hLc
  have hiu := (DeGiorgi.MemW1p.someWitness hP.1.1).memLp.integrable_mul hL
  have hiN := (continuous_memLp_two_bounded hΩ hb hN.continuous).integrable_mul hL
  change IntegrableOn (fun x=>u x*Laplacian.laplacian φ x) Ω at hiu
  change IntegrableOn (fun x=>N x*Laplacian.laplacian φ x) Ω at hiN
  simp_rw [sub_mul]
  rw [integral_sub hiu hiN,huD,hND,sub_self]

/-- In the native complex-plane coordinates the same remainder is genuinely
real analytic, including points on an interior reflection axis. -/
theorem newton_remainder_complex_analytic {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R)
    {g u N : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume,y∉closedBall (0:E) R → g y=0)
    (hN : ContDiff ℝ 1 N) (he : EqOn N (newtonPotential g) (closedBall 0 R))
    (hP : IsH01Poisson Ω g u) (hu : ContDiffOn ℝ 1 u Ω)
    {z : ℂ} (hz : planeComplex.symm z∈Ω) :
    AnalyticAt ℝ (fun w : ℂ=>u (planeComplex.symm w)-N (planeComplex.symm w)) z := by
  have hh := newton_remainder_harmonic hΩ hb hR hΩR hg hs hN he hP hu
    (planeComplex.symm z) hz
  apply HarmonicAt.analyticAt
  refine ⟨hh.1.comp z planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
  filter_upwards [(planeComplex.symm.continuous.continuousAt (x:=z)).tendsto.eventually hh.2]
    with w hw
  have hl := planeComplex.symm.laplacian_comp (fun x=>u x-N x) w
  exact hl.trans hw

end RadialPower.SharpSchauder
