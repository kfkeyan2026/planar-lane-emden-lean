import NonlinearClosedEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_weighted_nonlinear_map_half_contraction {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} {p q C₀ CL CN r:ℝ}
    (hp:1 < p) (hq:1 < q) (hCL:0 ≤ CL) (hCN:0 ≤ CN)
    (hr:0 < r) (hrad:2*r ≤ C₀/p)
    (b c:closure Ω →ᵇ ℝ)
    (hN:NonlinearRemainderEstimates Ω w (closedDatumExtension b) (closedDatumExtension c) p q CN C₀)
    (L:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)))
    (R:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hL:∀f,‖L f‖ ≤ CL*p*pairWeightedSize w f)
    (hsmall:4*CL*CN*p^2*r ≤ 1/2)
    (z z':(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (hz:‖z‖ ≤ r) (hz':‖z'‖ ≤ r) :
    ‖L (-R+closedNonlinearPair hb p q hp hq b c z)-
      L (-R+closedNonlinearPair hb p q hp hq b c z')‖ ≤ (1/2)*‖z-z'‖ := by
  let N:=closedNonlinearPair hb p q hp hq b c
  have he:L (-R+N z)-L (-R+N z')=L (N z-N z'):=by
    rw [←L.map_sub]
    congr 1
    abel
  rw [he]
  calc
    _ ≤ CL*p*pairWeightedSize w (N z-N z'):=hL _
    _ ≤ CL*p*(4*CN*p*r*‖z-z'‖):=mul_le_mul_of_nonneg_left
      (closed_nonlinear_pair_lipschitz hb hp hq hCN b c hN hr hrad z z' hz hz')
      (mul_nonneg hCL (by linarith : 0 ≤ p))
    _ = (4*CL*CN*p^2*r)*‖z-z'‖:=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

end RadialPower.NonlinearFixedPoint
