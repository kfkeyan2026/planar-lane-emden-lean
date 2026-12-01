import PowerParameterComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Composition with a smooth nonnegative parameter gives genuine, two-sided
smoothness on the ambient space. The source is only used on its physical
parameter half-plane. -/
theorem parameterPower_contDiffAt_nonnegative_composition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {ρ z : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ N ρ x) (hz : ContDiffAt ℝ N z x)
    (hρ0 : ∀ a, 0 ≤ ρ a) (hN : (N:ℝ)*ρ x < 1) :
    ContDiffAt ℝ N (fun a => parameterPower (ρ a) (z a)) x := by
  apply contDiffWithinAt_univ.mp
  exact (parameterPower_contDiffWithinAt N (hρ0 x) hN).comp x
    (hρ.prodMk hz).contDiffWithinAt (fun a _ => hρ0 a)

/-- A neighborhood version permits a positive, varying exponent ratio. -/
theorem parameterPower_contDiffAt_eventually_nonnegative_composition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {ρ z : E → ℝ} {x : E}
    (hρ : ContDiffAt ℝ N ρ x) (hz : ContDiffAt ℝ N z x)
    (hρ0 : ∀ᶠ a in 𝓝 x, 0 ≤ ρ a) (hx : 0 ≤ ρ x)
    (hN : (N:ℝ)*ρ x < 1) :
    ContDiffAt ℝ N (fun a => parameterPower (ρ a) (z a)) x := by
  have h := (parameterPower_contDiffWithinAt N hx hN).comp x
    (s := {a | 0 ≤ ρ a}) (hρ.prodMk hz).contDiffWithinAt (fun a ha => ha)
  exact h.contDiffAt hρ0

/-- The squared physical parameter, with an arbitrary smooth spatial
argument, is C^N also at t=0 and at every positive-part threshold. -/
theorem parameterPower_square_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {t z : E → ℝ} {x : E}
    (ht : ContDiffAt ℝ N t x) (hz : ContDiffAt ℝ N z x)
    (hN : (N:ℝ)*(t x)^2 < 1) :
    ContDiffAt ℝ N (fun a => parameterPower ((t a)^2) (z a)) x :=
  parameterPower_contDiffAt_nonnegative_composition N (ht.pow 2) hz
    (fun a => sq_nonneg (t a)) hN

theorem parameterPower_square_ratio_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {t κ z : E → ℝ} {x : E}
    (ht : ContDiffAt ℝ N t x) (hκ : ContDiffAt ℝ N κ x)
    (hz : ContDiffAt ℝ N z x) (hk : 0 < κ x)
    (hN : (N:ℝ)*((t x)^2/κ x) < 1) :
    ContDiffAt ℝ N (fun a => parameterPower ((t a)^2/κ a) (z a)) x := by
  apply parameterPower_contDiffAt_eventually_nonnegative_composition N
    ((ht.pow 2).div hκ hk.ne') hz _ (div_nonneg (sq_nonneg _) hk.le) hN
  filter_upwards [hκ.continuousAt.eventually (Ioi_mem_nhds hk)] with a ha
  exact div_nonneg (sq_nonneg _) ha.le

def squaredParameterSource (p : ℝ×ℝ) : ℝ := parameterPower (p.1^2) p.2

theorem squaredParameterSource_contDiffAt (N : ℕ) {p : ℝ×ℝ}
    (hN : (N:ℝ)*p.1^2 < 1) : ContDiffAt ℝ N squaredParameterSource p :=
  parameterPower_square_contDiffAt N contDiffAt_fst contDiffAt_snd hN

theorem squaredParameterSource_contDiffAt_zero (N : ℕ) (z : ℝ) :
    ContDiffAt ℝ N squaredParameterSource (0,z) := by
  apply squaredParameterSource_contDiffAt N
  norm_num

theorem squaredParameterSource_even (t z : ℝ) :
    squaredParameterSource (-t,z)=squaredParameterSource (t,z) := by
  simp [squaredParameterSource]

theorem squaredParameterSource_zero (z : ℝ) :
    squaredParameterSource (0,z)=Real.exp z := by
  simp [squaredParameterSource,parameterPower_zero]

end RadialPower

#print axioms RadialPower.parameterPower_square_contDiffAt
#print axioms RadialPower.parameterPower_square_ratio_contDiffAt
#print axioms RadialPower.squaredParameterSource_contDiffAt_zero
