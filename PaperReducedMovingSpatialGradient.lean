import ReducedMovingSpatialGradient
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedBanachMovingTaylor
import PaperReducedHarmonicFirstJetTaylor

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Transport ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform actual spatial Taylor jets imply differentiation of the moving
spatial gradient, without a joint differentiability hypothesis. -/
theorem two_jet_taylor_moving_gradient
    (S : Set E) (F : ℝ→E→ℝ) (D : E→ℝ)
    (hF : ∀t,ContDiff ℝ 2 (F t)) (hD : ContDiff ℝ 2 D)
    (hT : ∀ε:ℝ,0<ε → ∀ᶠt in 𝓝 (0:ℝ),∀x∈S,∀n:ℕ,n≤1 →
      ‖iteratedFDeriv ℝ n (fun y=>F t y-F 0 y-t*D y) x‖≤ε*|t|)
    (X : ℝ→E) (v : E) (hX : HasDerivAt X v 0)
    (hXS : ∀ᶠt in 𝓝 (0:ℝ),X t∈S) :
    HasDerivAt (fun t=>fderiv ℝ (F t) (X t))
      (fderiv ℝ D (X 0)+fderiv ℝ (fderiv ℝ (F 0)) (X 0) v) 0 := by
  apply uniform_taylor_moving_evaluation_banach S
    (fun t=>fderiv ℝ (F t)) (fderiv ℝ D) X v hX hXS
    (((hF 0).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) (X 0))
    ((hD.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous.continuousWithinAt)
  intro ε hε
  filter_upwards [hT ε hε] with t ht
  intro x hx
  have hdt := ((hF t).differentiable (by norm_num) x).hasFDerivAt
  have hd0 := ((hF 0).differentiable (by norm_num) x).hasFDerivAt
  have hdD := (hD.differentiable (by norm_num) x).hasFDerivAt
  have he := ((hdt.sub hd0).sub (hdD.const_smul t)).fderiv
  have hh := ht x hx 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hh
  change ‖fderiv ℝ (F t-F 0-t • D) x‖≤ε*|t| at hh
  rw [he] at hh
  exact hh

/-- The actual weak harmonic lifting also differentiates along a moving
observation point in its spatial gradient. -/
theorem harmonic_family_moving_gradient
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (F : ℝ→E→ℝ) (D : E→ℝ) (H : ℝ→E→ℝ) (HD : E→ℝ)
    (hF : ∀t,ContDiff ℝ 2 (F t)) (hD : ContDiff ℝ 2 D)
    (hlocal : ∀ᶠt in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
      DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContDiffOn ℝ 1 (H t) (closure Ω))
    (hH0 : HarmonicOnNhd (H 0) Ω)
    (hDw : IsWeakHarmonic Ω HD) (hDt : DeGiorgi.MemH01 (fun x=>HD x-D x) Ω)
    (hHD : ContDiffOn ℝ 1 HD (closure Ω))
    (hT : ∀ε:ℝ,0<ε → ∀ᶠt in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>F t y-F 0 y-t*D y) x‖≤ε*|t|)
    (X : ℝ→E) (v : E) (hX : HasDerivAt X v 0) (hx : X 0∈Ω) :
    HasDerivAt (fun t=>fderiv ℝ (H t) (X t))
      (fderiv ℝ HD (X 0)+fderiv ℝ (fderiv ℝ (H 0)) (X 0) v) 0 := by
  have hHDΩ : ContDiffOn ℝ 1 HD Ω := hHD.mono subset_closure
  have hfd : ContinuousOn (fderiv ℝ HD) Ω :=
    hHDΩ.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  exact uniform_taylor_moving_evaluation_banach Ω
    (fun t=>fderiv ℝ (H t)) (fderiv ℝ HD) X v hX
    (hX.continuousAt.eventually (hΩ.mem_nhds hx))
    (((hH0 (X 0) hx).1.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt (by norm_num))
    (hfd (X 0) hx)
    (harmonic_family_uniform_first_jet_taylor hΩ hb hgraph F D H HD
      hF hD hlocal hDw hDt hHD hT)

end PlanarArxiv.Construction
