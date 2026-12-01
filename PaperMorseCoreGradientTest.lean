import PaperNonlinearActualAnnularGradient
import LinearPhysicalScaleBounds
import NonlinearScaledGradient

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric
open scoped Topology
namespace PlanarArxiv.Construction
open RadialPower.ProjectedLinear RadialPower.Residual
open RadialPower.NonlinearFixedPoint RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- At every interior point admitting a two-scale disk the spatial
correction has a small scaled gradient, including at a peak center. -/
theorem small_scaled_gradient_of_weight {N:ℕ} {Ω:Set E} {p κ H σ:ℝ}
    (hp:0≤p) (hκ:0<κ) (hσ:0≤2+σ) (ell:Fin N→ℝ) (hell:∀j,|ell j|≤H) (ξ:Fin N→E)
    (M D:ℝ) (hM:0≤M) (hD:0≤D):
    let δ:=fun j=>Real.exp (-(p*concentrationRate κ+ell j))
    ∀G>0,(∀(u:E→ℝ) (x:E) (r L:ℝ),0<r→0≤L→ ContDiffOn ℝ 2 u (ball x (2*r))→
      (∀y∈ball x r,|u y|≤L)→(∀y∈ball x r,r^2*|Laplacian.laplacian u y|≤L)→
        |u x|+r*‖fderiv ℝ u x‖≤G*L)→
    ∀{a:ℝ},0≤a→∀u:E→ℝ,ContDiffOn ℝ 2 u Ω→(∀y∈Ω,|u y|≤M*a)→
      (∀y∈Ω,|Laplacian.laplacian u y|≤D*a*residualWeight σ δ ξ y)→
      ∀i x,ball x (2*δ i)⊆Ω→
      δ i*‖fderiv ℝ u x‖≤G*(M+D*(Real.exp (2*H)+N*Real.exp (4*H)))*a:=by
  intro δ G _hG hest a ha u hu hval hlap i x hx
  let W:=Real.exp (2*H)+N*Real.exp (4*H)
  have hW:0≤W:=by dsimp [W];positivity
  have hδ:0<δ i:=Real.exp_pos _
  have hball:ball x (δ i)⊆Ω:=(ball_subset_ball (by linarith : δ i≤2*δ i)).trans hx
  have h := hest u x (δ i) ((M+D*W)*a) hδ (by positivity) (hu.mono hx)
    (fun y hy=>(hval y (hball hy)).trans (by nlinarith only [mul_nonneg (mul_nonneg hD hW) ha])) (by
      intro y hy
      have hw:=actual_rescaled_weight_bound hp hκ hσ ell hell ξ i y
      change (δ i)^2*residualWeight σ δ ξ y≤W at hw
      calc
        _≤(δ i)^2*(D*a*residualWeight σ δ ξ y):=mul_le_mul_of_nonneg_left (hlap y (hball hy)) (sq_nonneg _)
        _=(D*a)*((δ i)^2*residualWeight σ δ ξ y):=by ring
        _≤(D*a)*W:=mul_le_mul_of_nonneg_left hw (mul_nonneg hD ha)
        _≤_:=by nlinarith only [mul_nonneg hM ha])
  dsimp only [W] at h
  linarith only [h,abs_nonneg (u x)]

end PlanarArxiv.Construction
