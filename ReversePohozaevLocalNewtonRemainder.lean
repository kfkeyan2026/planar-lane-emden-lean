import LinearLocalNewtonDecomposition
import SharpWeakClassicalPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open SignedGreen ProjectedLinear DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A true entire classical Poisson solution minus the literal Newton
potential of the source restricted to a disk is harmonic in that disk.
The compact-support source, weak identity and all bounds are constructed. -/
theorem classical_poisson_local_newton_remainder {u f : E→ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f)
    (hP : ∀x,-Laplacian.laplacian u x=f x) {R : ℝ} (hR : 0<R) :
    ∃N : E→ℝ,ContDiff ℝ 1 N ∧
      EqOn N (newtonPotential ((ball (0:E) R).indicator f)) (closedBall 0 R) ∧
      HarmonicOnNhd (fun x=>u x-N x) (ball 0 R) := by
  obtain ⟨B,hBu⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨C,hCf⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hf.continuousOn
  let M : ℝ := |B|+|C|+1
  have hM : 0≤M := by dsimp [M]; positivity
  have hub (x : E) (hx : x∈ball (0:E) R) : |u x|≤M := by
    have hh := hBu x (ball_subset_closedBall hx)
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_abs_self B).trans (by dsimp [M]; linarith [abs_nonneg C]))
  have hfb : ∀ᵐx∂volume.restrict (ball (0:E) R),|f x|≤M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hh := hCf x (ball_subset_closedBall hx)
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_abs_self C).trans (by dsimp [M]; linarith [abs_nonneg B]))
  have hdist : ∀φ : E→ℝ,DeGiorgi.IsSmoothTestOn (ball (0:E) R) φ →
      (∫x in ball (0:E) R,u x*Laplacian.laplacian φ x)=-(∫x in ball (0:E) R,f x*φ x) := by
    intro φ hφ
    have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by norm_cast : (2:ℕ∞ω)≤∞)
    have hparts := integral_smul_laplacian_eq_integral_laplacian_smul
      (μ:=volume) hφ2 hφ.2.1 (fun x _=>hu.contDiffAt (x:=x))
    simp only [smul_eq_mul,mul_comm (φ _),mul_comm (Laplacian.laplacian φ _)] at hparts
    have hzero (x : E) (hx : x∉ball (0:E) R) : φ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun ht=>hx (hφ.2.2 ht))
    have hLzero (x : E) (hx : x∉ball (0:E) R) : Laplacian.laplacian φ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun ht=>hx (hφ.2.2 (tsupport_laplacian_subset φ ht)))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [hLzero x hx,mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [hzero x hx,mul_zero]),← hparts]
    have he (x : E) : Laplacian.laplacian u x*φ x=-(f x*φ x) := by rw [← hP x]; ring
    simp_rw [he,integral_neg]
  obtain ⟨_A,_hA,hmain⟩ := bounded_poisson_harmonic_decomposition hR
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨N,hN,he,_hNb,_hNh,hh,_hval⟩ := hmain u f hu.continuous
    hf.aestronglyMeasurable.restrict M hM hfb hub hdist
  exact ⟨N,hN,he,hh⟩

end RadialPower.ReversePohozaev
