import TransportCorrectionCommutator
import LinearTestingWeightBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The transport field is constant on every actual multiplier support.
This uses the manuscript's separated cores and the two distinct cutoffs. -/
theorem transport_cutoff_fderiv_mul_testing_eq_zero {N : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) {ξ : Fin N → E}
    (hsep : ∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ χ : ℝ → ℝ} (hζone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hζcut : ∀r,7*ρ/2 ≤ r → ζ r=0) (hχcut : ∀r,2*ρ ≤ r → χ r=0)
    (δ : Fin N → ℝ) (i j : Fin N) (k h : Fin 2) (x : E) :
    classicalPartial (fun y=>ζ ‖y-ξ i‖) k x *
      translationTestingWeight χ (δ j) (ξ j) h x=0 := by
  by_cases hx : 2*ρ ≤ ‖x-ξ j‖
  · simp only [translationTestingWeight,hχcut _ hx,zero_mul,mul_zero]
  · have hxj : ‖x-ξ j‖ < 2*ρ:=lt_of_not_ge hx
    have hinner : ∀y:E,‖y‖ < 13*ρ/4 → ζ ‖y‖=1:=
      fun y hy=>hζone _ (norm_nonneg _) hy.le
    have houter : ∀y:E,7*ρ/2 ≤ ‖y‖ → ζ ‖y‖=0:=fun y hy=>hζcut _ hy
    have hregion : ‖x-ξ i‖ < 13*ρ/4 ∨ 7*ρ/2 < ‖x-ξ i‖:=by
      by_cases hij : i=j
      · subst j
        exact Or.inl (by linarith)
      · right
        have hxmem : x∈ball (ξ j) (4*ρ):=by
          rw [mem_ball,dist_eq_norm]
          linarith
        have hxnot : x∉ball (ξ i) (4*ρ):=
          fun hi=>Set.disjoint_left.mp (hsep i j hij) hi hxmem
        have hfar : 4*ρ ≤ ‖x-ξ i‖:=by
          simpa only [mem_ball,dist_eq_norm,not_lt] using hxnot
        linarith
    have hD:=(fixed_cutoff_derivatives_zero hinner houter (ξ i) x hregion).1
    simp only [classicalPartial,hD,zero_apply,zero_mul]

/-- The divergence contribution in the differentiated moment vanishes for
the actual multiplier, even before imposing any orthogonality equation. -/
theorem transport_moment_divergence_term_eq_zero {N : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) {ξ : Fin N → E}
    (hsep : ∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ χ : ℝ → ℝ} (hζone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hζcut : ∀r,7*ρ/2 ≤ r → ζ r=0) (hχcut : ∀r,2*ρ ≤ r → χ r=0)
    (δ : Fin N → ℝ) (i j : Fin N) (k h : Fin 2) (Ω : Set E) (D f g : E → ℝ) :
    (∫x in Ω,(D x+classicalPartial (fun y=>ζ ‖y-ξ i‖) k x *
      translationTestingWeight χ (δ j) (ξ j) h x)*(f x+g x))=
      ∫x in Ω,D x*(f x+g x) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x=>by
    dsimp only
    rw [transport_cutoff_fderiv_mul_testing_eq_zero hρ hsep hζone hζcut hχcut δ i j k h x,
      add_zero]

end RadialPower.TransportCorrection

