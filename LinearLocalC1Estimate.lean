import LinearLocalClassicalDecomposition
import LinearPlaneHarmonicJets
import LinearLocalJetModulus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine local C1 bound and common gradient modulus derived from the
Poisson equation and only value/forcing bounds. No derivative bound is an input. -/
theorem local_poisson_uniform_C1_modulus {R a : ℝ}
    (hR : 0<R) (ha : 0<a) (ha1 : a<1) :
    ∃ C : ℝ,0<C ∧ ∀(u f:E→ℝ), ContDiffOn ℝ 2 u (ball 0 (2*R)) →
      AEStronglyMeasurable f (volume.restrict (ball 0 R)) →
      (∀x∈ball (0:E) R,-Laplacian.laplacian u x=f x) →
      ∀ M:ℝ,0≤M → (∀ᵐx ∂volume.restrict (ball 0 R),|f x|≤M) →
      (∀x∈ball (0:E) R,|u x|≤M) →
      (∀x∈closedBall (0:E) (R/4), |u x|+‖fderiv ℝ u x‖≤C*M) ∧
      (∀x∈closedBall (0:E) (R/4),∀y∈closedBall (0:E) (R/4),
        ‖fderiv ℝ u x-fderiv ℝ u y‖≤C*M*(‖x-y‖+‖x-y‖^a)) := by
  obtain ⟨CN,hCN,hN⟩ := local_classical_poisson_decomposition hR ha ha1
  obtain ⟨CH,hCH,hH⟩ := plane_harmonic_uniform_two_jet_bound hR
  let C : ℝ := 1+CN+CH*(CN+1)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u f hu hf he M hM hfb hub
  obtain ⟨N,hNC,hNb,hNh,hHH,hHb⟩ := hN u f hu hf he M hM hfb hub
  let H : E→ℝ := fun x=>u x-N x
  have hHJ := hH H ((CN+1)*M) (by positivity) hHH hHb
  have hsmall (x:E) (hx:x∈closedBall (0:E) (R/4)) : x∈ball (0:E) R := by
    have hxn := mem_closedBall.mp hx
    apply mem_ball.mpr
    linarith
  have huD (x:E) (hx:x∈closedBall (0:E) (R/4)) : DifferentiableAt ℝ u x := by
    apply ((hu x (by
      have hxn := mem_closedBall.mp hx
      apply mem_ball.mpr
      linarith)).contDiffAt (isOpen_ball.mem_nhds (by
        have hxn := mem_closedBall.mp hx
        apply mem_ball.mpr
        linarith))).differentiableAt (by norm_num)
  have hND (x:E) : DifferentiableAt ℝ N x := hNC.differentiable (by norm_num) x
  have hDe (x:E) (hx:x∈closedBall (0:E) (R/4)) :
      fderiv ℝ u x = fderiv ℝ H x+fderiv ℝ N x := by
    change fderiv ℝ u x = fderiv ℝ (u-N) x+fderiv ℝ N x
    rw [fderiv_sub (huD x hx) (hND x)]
    exact (sub_add_cancel _ _).symm
  have hHD (x:E) (hx:x∈closedBall (0:E) (R/4)) :
      ‖fderiv ℝ H x‖≤CH*((CN+1)*M) := by
    simpa only [norm_iteratedFDeriv_one] using (hHJ x hx).2 1 (by norm_num)
  constructor
  · intro x hx
    rw [hDe x hx]
    have hbN : ‖fderiv ℝ N x‖≤CN*M := (le_add_of_nonneg_left (abs_nonneg _)).trans (hNb x)
    have hh := norm_add_le (fderiv ℝ H x) (fderiv ℝ N x)
    have hv := hub x (hsmall x hx)
    have hgrad := hHD x hx
    dsimp [C]
    nlinarith only [hh,hv,hgrad,hbN]
  · intro x hx y hy
    have hLip : ‖fderiv ℝ H x-fderiv ℝ H y‖≤CH*((CN+1)*M)*‖x-y‖ :=
      second_jet_bound_gradient_lipschitz (convex_closedBall (0:E) (R/4))
        (fun z hz=>(hHJ z hz).1) (fun z hz=>(hHJ z hz).2 2 le_rfl) hx hy
    have hNx : ‖x‖≤R := by
      have hh := mem_closedBall.mp hx
      simp only [dist_zero_right] at hh
      linarith
    have hNy : ‖y‖≤R := by
      have hh := mem_closedBall.mp hy
      simp only [dist_zero_right] at hh
      linarith
    have hNL := hNh x y hNx hNy
    rw [hDe x hx,hDe y hy]
    have heq : fderiv ℝ H x+fderiv ℝ N x-(fderiv ℝ H y+fderiv ℝ N y)=
        (fderiv ℝ H x-fderiv ℝ H y)+(fderiv ℝ N x-fderiv ℝ N y) := by abel
    rw [heq]
    apply (norm_add_le _ _).trans
    apply (add_le_add hLip hNL).trans
    have h0 := norm_nonneg (x-y)
    have h1 := Real.rpow_nonneg h0 a
    have h2 : 0≤CN*M*‖x-y‖ := by positivity
    have h3 : 0≤CH*((CN+1)*M)*‖x-y‖^a := by positivity
    have h4 : 0≤M*(‖x-y‖+‖x-y‖^a) := by positivity
    dsimp [C]
    nlinarith only [h2,h3,h4]

end RadialPower.ProjectedLinear
