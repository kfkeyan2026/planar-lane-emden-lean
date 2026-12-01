import NonlinearWeightedFixedPoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal exponentially small fixed point is constructed with one
threshold and one radius coefficient preceding the parameter, the concrete
continuous function space, its weight, its background and its inverse. -/
theorem uniform_closed_weighted_fixed_point {k₀ k₁ η C₀ CL CR CN:ℝ}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hη:0 < η) (hC₀:0 < C₀)
    (hCL:0 ≤ CL) (hCR:0 ≤ CR) (hCN:0 ≤ CN) :
    ∃P M:ℝ,0 < P ∧ 0 < M ∧ ∀p κ:ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      ∀hp:1 < p,∀hq:1 < κ*p,
      let a:=(Real.exp (-(p*concentrationRate κ)))^η
      2*M*a ≤ C₀/p ∧ ∀Ω:Set E,∀hb:Bornology.IsBounded Ω,∀w:E→ℝ,
      ∀b c:closure Ω →ᵇ ℝ,
      NonlinearRemainderEstimates Ω w (closedDatumExtension b) (closedDatumExtension c) p (κ*p) CN C₀ →
      ∀L:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)),
      ∀R:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      (∀f,‖L f‖ ≤ CL*p*pairWeightedSize w f) → pairWeightedSize w R ≤ CR*a/p →
      ∃z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
        ‖z‖ ≤ M*a ∧ ‖z.1‖+‖z.2‖ ≤ 2*M*a ∧
        L (-R+closedNonlinearPair hb p (κ*p) hp hq b c z)=z ∧
        ∀z',‖z'‖ ≤ M*a → L (-R+closedNonlinearPair hb p (κ*p) hp hq b c z')=z' → z'=z := by
  let M:ℝ:=2*CL*CR+1
  have hM:0 < M:=by dsimp [M]; positivity
  obtain ⟨P,hP,hh⟩:=actual_concentration_contraction_threshold hk₀ hk hη hM
    (show 0 ≤ 4*CL*CN*M by positivity) (show 0 < C₀/2 by positivity)
  refine ⟨P,M,hP,hM,?_⟩
  intro p κ hpP hκ hp hq
  obtain ⟨ha,hrad,hsmall⟩:=hh p κ hpP hκ
  let a:ℝ:=(Real.exp (-(p*concentrationRate κ)))^η
  have hr:0 < M*a:=mul_pos hM ha
  have hrad':2*(M*a) ≤ C₀/p := by
    have he:(C₀/2)/p=(C₀/p)/2:=by ring
    rw [he] at hrad
    dsimp [a]
    linarith
  refine ⟨by simpa only [mul_assoc] using hrad',?_⟩
  intro Ω hb w b c hN L R hL hR
  obtain ⟨z,hz,hfix,hunique⟩:=closed_weighted_nonlinear_fixed_point hb hp hq hCL hCR hCN
    ha hr hrad' b c hN L R hL hR
    (by dsimp [M]; nlinarith [ha.le])
    (by dsimp [a]; nlinarith [hsmall])
  refine ⟨z,hz,?_,hfix,hunique⟩
  have hs:=closed_pair_component_norms_le z
  nlinarith [hs,hz]

end RadialPower.NonlinearFixedPoint
