import NonlinearClosedEstimates
import NonlinearBanachContraction
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine fixed point on the complete continuous closed-domain pair,
using the manuscript weighted forcing estimates directly. In particular, no
unweighted bound for the inverse is substituted for its weighted estimate. -/
theorem closed_weighted_nonlinear_fixed_point {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} {p q C₀ CL CR CN a r:ℝ}
    (hp:1 < p) (hq:1 < q) (hCL:0 ≤ CL) (hCR:0 ≤ CR) (hCN:0 ≤ CN)
    (ha:0 < a) (hr:0 < r) (hrad:2*r ≤ C₀/p)
    (b c:closure Ω →ᵇ ℝ)
    (hN:NonlinearRemainderEstimates Ω w (closedDatumExtension b) (closedDatumExtension c) p q CN C₀)
    (L:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)))
    (R:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hL:∀f,‖L f‖ ≤ CL*p*pairWeightedSize w f)
    (hR:pairWeightedSize w R ≤ CR*a/p)
    (hsize:2*CL*CR*a ≤ r) (hsmall:4*CL*CN*p^2*r ≤ 1/2) :
    ∃z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),‖z‖ ≤ r ∧
      L (-R+closedNonlinearPair hb p q hp hq b c z)=z ∧
      ∀z',‖z'‖ ≤ r → L (-R+closedNonlinearPair hb p q hp hq b c z')=z' → z'=z := by
  let X:=((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
  let N:X→X:=closedNonlinearPair hb p q hp hq b c
  have hp0:0 < p:=by linarith
  have hR':‖L R‖ ≤ (CL*CR)*a := by
    calc
      _ ≤ CL*p*pairWeightedSize w R:=hL R
      _ ≤ CL*p*(CR*a/p):=mul_le_mul_of_nonneg_left hR (mul_nonneg hCL hp0.le)
      _ = _:=by field_simp
  have hN':∀z:X,‖z‖ ≤ r → ‖L (N z)‖ ≤ (4*CL*CN*p^2)*‖z‖^2 := by
    intro z hz
    calc
      _ ≤ CL*p*pairWeightedSize w (N z):=hL (N z)
      _ ≤ CL*p*(4*CN*p*‖z‖^2):=mul_le_mul_of_nonneg_left
        (closed_nonlinear_pair_quadratic hb hp hq hCN b c hN hr hrad z hz) (mul_nonneg hCL hp0.le)
      _ = _:=by ring
  have hLip:∀z z':X,‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖L (N z)-L (N z')‖ ≤ (4*CL*CN*p^2)*r*‖z-z'‖ := by
    intro z z' hz hz'
    rw [←L.map_sub]
    calc
      _ ≤ CL*p*pairWeightedSize w (N z-N z'):=hL (N z-N z')
      _ ≤ CL*p*(4*CN*p*r*‖z-z'‖):=mul_le_mul_of_nonneg_left
        (closed_nonlinear_pair_lipschitz hb hp hq hCN b c hN hr hrad z z' hz hz') (mul_nonneg hCL hp0.le)
      _ = _:=by ring
  obtain ⟨z,hz,hfix,huniq⟩:=inverse_nonlinear_fixed_point
    (ContinuousLinearMap.id ℝ X) (L R) (fun z=>L (N z))
    (p:=1) (a:=a) (r:=r) (CL:=1) (CR:=CL*CR) (CN:=4*CL*CN*p^2)
    (by norm_num) ha.le hr (by norm_num) (mul_nonneg hCL hCR) (by positivity)
    (by simpa only [mul_one] using (show ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 from ContinuousLinearMap.norm_id_le))
    (by simpa only [div_one] using hR') (by nlinarith [hsize])
    (by simpa only [one_mul,one_pow,mul_one] using hsmall)
    (by simpa only [mul_one] using hN') (by simpa only [mul_one] using hLip)
  have he (u:X):(ContinuousLinearMap.id ℝ X) (-L R+L (N u))=L (-R+N u) := by
    simp only [ContinuousLinearMap.id_apply,map_add,map_neg]
  refine ⟨z,hz,(he z).symm.trans hfix,?_⟩
  intro z' hz' hfix'
  exact huniq z' hz' ((he z').trans hfix')

end RadialPower.NonlinearFixedPoint
