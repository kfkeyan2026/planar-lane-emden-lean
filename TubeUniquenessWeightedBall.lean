import NonlinearClosedEstimates
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.TubeUniqueness
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniqueness on any admissible enlarged ball follows from the actual
weighted inverse estimate. No unweighted inverse bound is substituted. -/
theorem closed_weighted_nonlinear_unique_in_ball {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {w : E → ℝ} {p q C₀ CL CN r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCL : 0 ≤ CL) (hCN : 0 ≤ CN)
    (hr : 0 < r) (hrad : 2*r ≤ C₀/p)
    (b c : closure Ω →ᵇ ℝ)
    (hN : NonlinearRemainderEstimates Ω w (closedDatumExtension b)
      (closedDatumExtension c) p q CN C₀)
    (L : ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)))
    (R z v : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (hL : ∀f, ‖L f‖ ≤ CL*p*pairWeightedSize w f)
    (hsmall : 4*CL*CN*p^2*r < 1)
    (hz : ‖z‖ ≤ r) (hv : ‖v‖ ≤ r)
    (hzfix : L (-R+closedNonlinearPair hb p q hp hq b c z)=z)
    (hvfix : L (-R+closedNonlinearPair hb p q hp hq b c v)=v) : z=v := by
  let T := closedNonlinearPair hb p q hp hq b c
  have hd : z-v=L (T z-T v) := by
    calc
      z-v = L (-R+T z)-L (-R+T v) := congrArg₂ (fun x y => x-y) hzfix.symm hvfix.symm
      _ = L ((-R+T z)-(-R+T v)) := (L.map_sub _ _).symm
      _ = L (T z-T v) := by congr 1; abel
  have hbound : ‖z-v‖ ≤ (4*CL*CN*p^2*r)*‖z-v‖ := by
    calc
      ‖z-v‖ = ‖L (T z-T v)‖ := congrArg norm hd
      _ ≤ CL*p*pairWeightedSize w (T z-T v) := hL _
      _ ≤ CL*p*(4*CN*p*r*‖z-v‖) := mul_le_mul_of_nonneg_left
        (closed_nonlinear_pair_lipschitz hb hp hq hCN b c hN hr hrad z v hz hv)
        (mul_nonneg hCL (by linarith : 0 ≤ p))
      _ = (4*CL*CN*p^2*r)*‖z-v‖ := by ring
  have he : ‖z-v‖=0 := by nlinarith [norm_nonneg (z-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

/-- Every fixed enlarged exponential radius has a common threshold for all
ratios and all actual weighted maps satisfying the previously proved bounds. -/
theorem uniform_closed_weighted_enlarged_uniqueness {k₀ k₁ η M C₀ CL CN : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hη : 0 < η) (hM : 0 < M)
    (hC₀ : 0 < C₀) (hCL : 0 ≤ CL) (hCN : 0 ≤ CN) :
    ∃P : ℝ, 0 < P ∧ ∀p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ →
      ∀hp : 1 < p, ∀hq : 1 < κ*p,
      let a := (Real.exp (-(p*concentrationRate κ)))^η
      2*M*a ≤ C₀/p ∧ ∀Ω : Set E, ∀hb : Bornology.IsBounded Ω, ∀w : E → ℝ,
      ∀b c : closure Ω →ᵇ ℝ,
      NonlinearRemainderEstimates Ω w (closedDatumExtension b)
        (closedDatumExtension c) p (κ*p) CN C₀ →
      ∀L : ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) →L[ℝ]
        ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)),
      ∀R z v : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      (∀f, ‖L f‖ ≤ CL*p*pairWeightedSize w f) →
      ‖z‖ ≤ M*a → ‖v‖ ≤ M*a →
      L (-R+closedNonlinearPair hb p (κ*p) hp hq b c z)=z →
      L (-R+closedNonlinearPair hb p (κ*p) hp hq b c v)=v → z=v := by
  obtain ⟨P,hP,hthreshold⟩ := actual_concentration_contraction_threshold hk₀ hk hη hM
    (show 0 ≤ 4*CL*CN*M by positivity) (show 0 < C₀/2 by positivity)
  refine ⟨P,hP,?_⟩
  intro p κ hpP hκ hp hq a
  obtain ⟨ha,hrad,hsmall⟩ := hthreshold p κ hpP hκ
  have hrad' : 2*(M*a) ≤ C₀/p := by
    have he : (C₀/2)/p=(C₀/p)/2 := by ring
    rw [he] at hrad
    change M*a ≤ (C₀/p)/2 at hrad
    linarith
  refine ⟨by simpa only [mul_assoc] using hrad',?_⟩
  intro Ω hb w b c hN L R z v hL hz hv hzfix hvfix
  apply closed_weighted_nonlinear_unique_in_ball hb hp hq hCL hCN
    (mul_pos hM ha) hrad' b c hN L R z v hL _ hz hv hzfix hvfix
  have hs : 4*CL*CN*p^2*(M*a) ≤ 1/2 := by
    change (4*CL*CN*M)*p^2*a ≤ 1/2 at hsmall
    nlinarith [hsmall]
  linarith

end RadialPower.TubeUniqueness
