import LinearWeakHarmonicPointwise
import LinearWeakPoissonDistribution
import ProjectionClassicalPointwisePoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A continuous global distributional solution with genuine C1 forcing is
the same classical C2 solution. No Dirichlet trace on an artificial ball is assumed. -/
theorem continuous_distribution_C1_forcing_classical {u f:E→ℝ}
    (hu:Continuous u) (hf:ContDiff ℝ 1 f)
    (hd:∀φ:E→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫x,u x*Laplacian.laplacian φ x)=-(∫x,f x*φ x)) :
    ContDiff ℝ 2 u ∧ ∀x,-Laplacian.laplacian u x=f x := by
  have hpoint (x:E):ContDiffAt ℝ 2 u x ∧ -Laplacian.laplacian u x=f x := by
    obtain ⟨r,hr,_hrΩ,N,hN,hNe⟩ := local_C1_poisson_particular isOpen_univ hf.contDiffOn (mem_univ x)
    let B:Set E := ball x r
    have hw:∀φ:E→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆B→
        (∫y in B,(u y-N y)*Laplacian.laplacian φ y)=0 := by
      intro φ hφ hc hs
      have ht:DeGiorgi.IsSmoothTestOn B φ := ⟨hφ,hc,hs⟩
      have hLzero (y:E) (hy:y∉B):Laplacian.laplacian φ y=0 :=
        image_eq_zero_of_notMem_tsupport (fun h=>hy
          (hs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
      have hzero (y:E) (hy:y∉B):φ y=0 :=
        image_eq_zero_of_notMem_tsupport (fun h=>hy (hs h))
      have hUd:(∫y in B,u y*Laplacian.laplacian φ y)=-(∫y in B,f y*φ y) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy=>by rw [hLzero y hy,mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy=>by rw [hzero y hy,mul_zero])]
        exact hd φ hφ hc
      let wN:DeGiorgi.MemW1pWitness 2 N B :=
        contDiffWitness isOpen_ball isBounded_ball (hN.of_le (by norm_num))
      have h1:=weak_witness_laplacian_distribution isOpen_ball isBounded_ball wN ht
      have h2:=witness_laplacian_test isOpen_ball isBounded_ball hN wN ht
      have hi:(∫y in B,(-Laplacian.laplacian N y)*φ y)=∫y in B,f y*φ y := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        exact congrArg (fun a:ℝ=>a*φ y) (hNe hy)
      have hNd:(∫y in B,N y*Laplacian.laplacian φ y)=-(∫y in B,f y*φ y) := by
        rw [hi] at h2
        linarith
      have hLc:Continuous (Laplacian.laplacian φ) :=
        continuous_iff_continuousAt.mpr (fun _=>
          (hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)).contDiffAt.continuousAt_laplacian)
      have hiL:=continuous_memLp_two_bounded isOpen_ball (isBounded_ball (x:=x) (r:=r)) hLc
      have hiu:IntegrableOn (fun y=>u y*Laplacian.laplacian φ y) B :=
        (continuous_memLp_two_bounded isOpen_ball isBounded_ball hu).integrable_mul hiL
      have hiN:IntegrableOn (fun y=>N y*Laplacian.laplacian φ y) B :=
        (continuous_memLp_two_bounded isOpen_ball isBounded_ball hN.continuous).integrable_mul hiL
      simp_rw [sub_mul]
      rw [integral_sub hiu hiN,hUd,hNd,sub_self]
    have hH:=continuous_weak_harmonicAt isOpen_ball (hu.sub hN.continuous) hw (mem_ball_self hr)
    have huc:ContDiffAt ℝ 2 u x := by
      have hh:=hH.1.add hN.contDiffAt
      simpa only [Pi.sub_apply,sub_add_cancel] using hh
    refine ⟨huc,?_⟩
    have hz:=hH.2.eq_of_nhds
    change Laplacian.laplacian (u-N) x=0 at hz
    rw [huc.laplacian_sub hN.contDiffAt] at hz
    have hn:=hNe (mem_ball_self hr)
    linarith
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x=>(hpoint x).1),fun x=>(hpoint x).2⟩

end RadialPower.ProjectedLinear
