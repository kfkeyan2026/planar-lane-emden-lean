import LinearScalarRegraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Filter
open scoped Topology
namespace RadialPower.ProjectedLinear

def tangentCos (m : ℝ) : ℝ := Real.cos (Real.arctan m)
def tangentSin (m : ℝ) : ℝ := Real.sin (Real.arctan m)

theorem tangentCos_pos (m : ℝ) : 0<tangentCos m := Real.cos_arctan_pos m

theorem tangentSin_eq_mul (m : ℝ) : tangentSin m=m*tangentCos m := by
  simp only [tangentSin,tangentCos,Real.sin_arctan,Real.cos_arctan]
  ring

theorem tangentCos_sq_add_sin_sq (m : ℝ) : (tangentCos m)^2+(tangentSin m)^2=1 :=
  Real.cos_sq_add_sin_sq _

def tangentAbscissa (ψ : ℝ→ℝ) (c t : ℝ) : ℝ :=
  tangentCos (deriv ψ c)*(t-c)+tangentSin (deriv ψ c)*(ψ t-ψ c)

def tangentOrdinate (ψ : ℝ→ℝ) (c t : ℝ) : ℝ :=
  -(tangentSin (deriv ψ c))*(t-c)+tangentCos (deriv ψ c)*(ψ t-ψ c)

/-- The original graph residual after the actual tangent rotation and translation. -/
def tangentSide (ψ : ℝ→ℝ) (c : ℝ) (z : ℝ×ℝ) : ℝ :=
  ψ c+tangentSin (deriv ψ c)*z.1+tangentCos (deriv ψ c)*z.2-
    ψ (c+tangentCos (deriv ψ c)*z.1-tangentSin (deriv ψ c)*z.2)

@[simp] theorem tangentAbscissa_center (ψ : ℝ→ℝ) (c : ℝ) : tangentAbscissa ψ c c=0 := by
  simp [tangentAbscissa]
@[simp] theorem tangentOrdinate_center (ψ : ℝ→ℝ) (c : ℝ) : tangentOrdinate ψ c c=0 := by
  simp [tangentOrdinate]

/-- Genuine orthogonal-coordinate inversion on every original graph point. -/
theorem tangent_curve_inverse (ψ : ℝ→ℝ) (c t : ℝ) :
    c+tangentCos (deriv ψ c)*tangentAbscissa ψ c t-
      tangentSin (deriv ψ c)*tangentOrdinate ψ c t=t ∧
    ψ c+tangentSin (deriv ψ c)*tangentAbscissa ψ c t+
      tangentCos (deriv ψ c)*tangentOrdinate ψ c t=ψ t := by
  have hu := tangentCos_sq_add_sin_sq (deriv ψ c)
  dsimp [tangentAbscissa,tangentOrdinate]
  constructor
  · linear_combination (t-c)*hu
  · linear_combination (ψ t-ψ c)*hu

/-- A genuine finite C4 graph, in its tangent coordinates, has an actual
 finite C4 regraph with zero central slope and exact boundary residual. -/
theorem tangent_C4_curve_regraph {ψ : ℝ→ℝ} {c : ℝ} (hψ : ContDiffAt ℝ 4 ψ c) :
    ∃ g τ : ℝ→ℝ, ContDiffAt ℝ 4 g 0 ∧ ContDiffAt ℝ 4 τ 0 ∧
      g 0=0 ∧ deriv g 0=0 ∧ τ 0=c ∧
      (∀ s, g s=tangentOrdinate ψ c (τ s)) ∧
      (∀ᶠ t in 𝓝 c, τ (tangentAbscissa ψ c t)=t) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), tangentAbscissa ψ c (τ s)=s) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), tangentSide ψ c (s,g s)=0) := by
  have hX : ContDiffAt ℝ 4 (tangentAbscissa ψ c) c := by
    unfold tangentAbscissa
    fun_prop
  have hY : ContDiffAt ℝ 4 (tangentOrdinate ψ c) c := by
    unfold tangentOrdinate
    fun_prop
  have hdψ := (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hdx : HasDerivAt (tangentAbscissa ψ c)
      (tangentCos (deriv ψ c)+tangentSin (deriv ψ c)*deriv ψ c) c := by
    convert! (((hasDerivAt_id c).sub_const c).const_mul (tangentCos (deriv ψ c))).add
        ((hdψ.sub_const (ψ c)).const_mul (tangentSin (deriv ψ c))) using 1
    simp only [mul_one]
  have hdy : HasDerivAt (tangentOrdinate ψ c) 0 c := by
    have h := (((hasDerivAt_id c).sub_const c).const_mul (-(tangentSin (deriv ψ c)))).add
        ((hdψ.sub_const (ψ c)).const_mul (tangentCos (deriv ψ c)))
    convert! h using 1
    simp only [mul_one,tangentSin_eq_mul]
    ring
  have hdxpos : 0<tangentCos (deriv ψ c)+tangentSin (deriv ψ c)*deriv ψ c := by
    rw [tangentSin_eq_mul]
    have he : tangentCos (deriv ψ c)+deriv ψ c*tangentCos (deriv ψ c)*deriv ψ c=
        tangentCos (deriv ψ c)*(1+(deriv ψ c)^2) := by ring
    rw [he]
    exact mul_pos (tangentCos_pos _) (by positivity)
  have hdX : deriv (tangentAbscissa ψ c) c≠0 := by rw [hdx.deriv]; exact ne_of_gt hdxpos
  obtain ⟨g,τ,hg,hτ,hτc,hgc,hgd,hgv,hleft,hright,_⟩ := scalar_C4_regraph hX hY hdX
  simp only [tangentAbscissa_center,tangentOrdinate_center] at hg hτ hτc hgc hgd hright
  have hdg : deriv g 0=0 := by simpa only [hdy.deriv,zero_div] using hgd.deriv
  refine ⟨g,τ,hg,hτ,hgc,hdg,hτc,hgv,hleft,hright,?_⟩
  filter_upwards [hright] with s hs
  have he := tangent_curve_inverse ψ c (τ s)
  rw [hs,← hgv s] at he
  dsimp only [tangentSide]
  rw [he.1,he.2,sub_self]

end RadialPower.ProjectedLinear
