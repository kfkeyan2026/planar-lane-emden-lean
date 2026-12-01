import SignedGreenLogKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def newtonPotential (g : E → ℝ) (x : E) : ℝ :=
  ∫ y, g y * (-(2*Real.pi)⁻¹ * Real.log ‖x-y‖)

/-- On any fixed bounded region the actual, uncut Newton potential of bounded
integrable data supported there is the restriction of a genuine globally C1
function with a uniform value and gradient bound. -/
theorem bounded_newtonPotential_C1_extension {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ C : ℝ,0<C ∧ ∀ (g : E → ℝ), Integrable g →
      (∀ᵐ y ∂volume, y∉S → g y=0) → ∀ M : ℝ,0≤M →
      (∀ᵐ y ∂volume, |g y|≤M) →
      ∃ N : E → ℝ, ContDiff ℝ 1 N ∧ EqOn N (newtonPotential g) S ∧
        ∀ x, |N x|+‖fderiv ℝ N x‖≤C*M := by
  obtain ⟨R,hR,hball⟩ := hS.subset_closedBall_lt 0 (0 : E)
  let χ : ContDiffBump (0 : ℂ) := ⟨2*R,3*R,by positivity,by linarith⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  let C := (∫ y,‖planarLogKernel χ y‖)+(∫ y,‖planarLogGradient χ y‖)+1
  have hC : 0<C := by
    dsimp [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro g hg hs M hM hb
  let N := fun x : E => ∫ y,g y*planarLogKernel χ (x-y)
  have hN := bounded_planarLogPotential_C1 hc χ.hasCompactSupport hg hM hb
  refine ⟨N,hN.1,?_,?_⟩
  · intro x hx
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hyS : y∈S
    · have hxR : ‖x‖≤R := by simpa using hball hx
      have hyR : ‖y‖≤R := by simpa using hball hyS
      have hd : ‖planeComplex (x-y)‖≤2*R := by
        rw [planeComplex.norm_map]
        exact (norm_sub_le x y).trans (by linarith)
      have hone : χ (planeComplex (x-y))=1 := χ.one_of_mem_closedBall (by
        simpa only [mem_closedBall,dist_zero_right] using hd)
      simp only [planarLogKernel,DifferentialGeometry.Analysis.truncatedLogKernel,
        hone,one_mul,planeComplex.norm_map]
    · simp only [hy hyS,zero_mul]
  · intro x
    have hv := (bounded_convolution_uniform_bound (integrable_planarLogKernel hc χ.hasCompactSupport)
      hg.aestronglyMeasurable hb x).2
    have hd := hN.2.2 x
    change |N x|≤M*(∫ y,‖planarLogKernel χ y‖) at hv
    dsimp only [C]
    nlinarith

end RadialPower.SignedGreen
