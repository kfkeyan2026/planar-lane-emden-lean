import FiniteExpansionSourceFirstVariation
import FiniteExpansionEvenRightDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The true second signed-parameter derivative produces exactly the
first-corrector forcing, as determined by the genuine right derivative. -/
theorem parameterPower_even_curve_half_second_deriv {z : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hz : ContDiffAt ℝ 4 z 0)
    (he : (fun t => z (-t)) =ᶠ[𝓝 0] z) :
    (1/2:ℝ)*iteratedDeriv 2 (fun t => parameterPower (a*t^2) (z t)) 0 =
      Real.exp (z 0)*((1/2:ℝ)*iteratedDeriv 2 z 0-a*(z 0)^2/2) := by
  let g := fun t => parameterPower (a*t^2) (z t)
  have hg : ContDiffAt ℝ 4 g 0 :=
    parameterPower_contDiffAt_nonnegative_composition 4
      (contDiffAt_const.mul (contDiffAt_id.pow 2)) hz
      (fun t => mul_nonneg ha (sq_nonneg t)) (by norm_num)
  have hge : (fun t => g (-t)) =ᶠ[𝓝 0] g := by
    filter_upwards [he] with t ht
    dsimp [g]
    rw [neg_sq,ht]
  have hgder := locally_even_sqrt_hasDerivWithinAt hg hge
  have hzder := parameterPower_curve_hasDerivWithinAt_zero ha
    (locally_even_sqrt_hasDerivWithinAt hz he)
  have hsame : (fun ρ => parameterPower (a*ρ) (z (Real.sqrt ρ))) =ᶠ[𝓝[Ici 0] 0]
      (fun ρ => g (Real.sqrt ρ)) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    dsimp [g]
    rw [Real.sq_sqrt hρ]
  have hgder' := hgder.congr_of_eventuallyEq_of_mem hsame (by simp : (0:ℝ)∈Ici 0)
  have hunique := uniqueDiffOn_Ici (0:ℝ) 0 (by simp)
  have hh := (hgder'.derivWithin hunique).symm.trans (hzder.derivWithin hunique)
  simpa only [Real.sqrt_zero,smul_eq_mul,g] using hh

theorem parameterPower_even_linear_curve_half_second_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {a : ℝ} (b : ℝ) (A : E →L[ℝ] ℝ)
    (ha : 0 ≤ a) (hy : ContDiffAt ℝ 4 y 0) (hy0 : y 0=0)
    (he : (fun t => y (-t)) =ᶠ[𝓝 0] y) :
    (1/2:ℝ)*iteratedDeriv 2 (fun t => parameterPower (a*t^2) (b+A (y t))) 0 =
      Real.exp b*(A ((1/2:ℝ) • iteratedDeriv 2 y 0)-a*b^2/2) := by
  have hz : ContDiffAt ℝ 4 (fun t => b+A (y t)) 0 :=
    contDiffAt_const.add (A.contDiff.contDiffAt.comp 0 hy)
  have hze : (fun t => b+A (y (-t))) =ᶠ[𝓝 0] (fun t => b+A (y t)) :=
    he.fun_comp (fun v => b+A v)
  have hh := parameterPower_even_curve_half_second_deriv ha hz hze
  have hlin : iteratedDeriv 2 (fun t => A (y t)) 0=A (iteratedDeriv 2 y 0) := by
    change (iteratedFDeriv ℝ 2 (A ∘ y) 0) (fun _ => (1:ℝ)) = _
    rw [A.iteratedFDeriv_comp_left (hy.of_le (by norm_num)) le_rfl]
    rfl
  rw [iteratedDeriv_const_add (by norm_num : 0 < (2:ℕ)),hlin,hy0,map_zero,add_zero] at hh
  simpa only [map_smul,smul_eq_mul] using hh

end RadialPower

#print axioms RadialPower.parameterPower_even_curve_half_second_deriv
