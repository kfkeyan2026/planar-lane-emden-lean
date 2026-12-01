import EndpointDiagonalSelection
import EndpointExhaustionSelection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

structure EndpointDiagonalSupply {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξstar : Fin N → E)
    (κ lowerP lowerQ : ℕ → ℝ) where
  p : ℕ → ℝ
  p_tendsto : Tendsto p atTop atTop
  q_tendsto : Tendsto (fun n => κ n*p n) atTop atTop
  prescribed_bounds : ∀ n, lowerP n < p n ∧ lowerQ n < κ n*p n
  data : (n : ℕ) → EndpointPositiveDatum Ω N (p n) (κ n)
  scalar_limit : ∀ ε > 0, ∀ᶠ n in atTop, EndpointScalarAccuracy (data n) ξstar ε
  outer_limit : ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    EndpointOuterAccuracy hΩ hb hg (data n) ξstar r ε
  measures_limit : ∀ ε > 0, ∀ᶠ n in atTop, EndpointMeasureAccuracy (data n) ξstar ε

namespace EndpointExhaustionSupply
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {ξstar : Fin N → E}

/-- The sizes are selected only after the ratios and both lower bounds.
All convergence properties use the very same selected positive datum. -/
theorem prescribed_diagonal (F : EndpointExhaustionSupply hΩ hb hg ξstar)
    (κ lowerP lowerQ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) :
    Nonempty (EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ) := by
  classical
  obtain ⟨p,hp,hplim,hqlim⟩ := EndpointExhaustion.prescribed_ratio_exponents
    F.growth F.growth_unbounded F.P κ (fun n => lowerP n+1) (fun n => lowerQ n+1) hκ
  let K (n : ℕ) : Icc (1/F.growth (p n)) (F.growth (p n)) :=
    ⟨κ n,(hp n).2.2.2.2.2.2.2⟩
  let D (n : ℕ) := F.data (p n) (hp n).1 (K n)
  refine ⟨{
    p := p
    p_tendsto := hplim
    q_tendsto := hqlim
    prescribed_bounds := fun n => ⟨by linarith [(hp n).2.2.1],by linarith [(hp n).2.2.2.1]⟩
    data := D
    scalar_limit := ?_
    outer_limit := ?_
    measures_limit := ?_
  }⟩
  · intro ε hε
    obtain ⟨Q,_,hQ⟩ := F.scalar_uniform ε hε
    filter_upwards [hplim.eventually (eventually_ge_atTop Q)] with n hn
    exact hQ (p n) (hp n).1 hn (K n)
  · intro r hr ε hε
    obtain ⟨Q,_,hQ⟩ := F.outer_uniform r hr ε hε
    filter_upwards [hplim.eventually (eventually_ge_atTop Q)] with n hn
    exact hQ (p n) (hp n).1 hn (K n)
  · intro ε hε
    obtain ⟨Q,_,hQ⟩ := F.measures_uniform ε hε
    filter_upwards [hplim.eventually (eventually_ge_atTop Q)] with n hn
    exact hQ (p n) (hp n).1 hn (K n)

end EndpointExhaustionSupply

namespace EndpointDiagonalSupply
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {ξstar : Fin N → E}
  {κ lowerP lowerQ : ℕ → ℝ}

theorem harmonic_exponent_identity (F : EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ)
    (n : ℕ) : endpointExponent (F.p n) (κ n) =
      2*F.p n*(κ n*F.p n)/(F.p n+κ n*F.p n) := by
  have hp : 0 < F.p n := lt_trans zero_lt_one (F.data n).hp
  have hq : 0 < κ n*F.p n := lt_trans zero_lt_one (F.data n).hq
  have hk : 0 < κ n := (mul_pos_iff_of_pos_right hp).mp hq
  have hkp : 1+κ n ≠ 0 := by positivity
  have hsum : F.p n+κ n*F.p n ≠ 0 := by positivity
  unfold endpointExponent endpointExponentRatio
  field_simp

theorem harmonic_exponent_tendsto (F : EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ) :
    Tendsto (fun n => endpointExponent (F.p n) (κ n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  filter_upwards [F.p_tendsto.eventually (eventually_ge_atTop L),
    F.q_tendsto.eventually (eventually_ge_atTop L)] with n hp hq
  rw [F.harmonic_exponent_identity]
  exact EndpointExhaustion.harmonic_exponent_lower_bound
    (lt_trans zero_lt_one (F.data n).hp) (lt_trans zero_lt_one (F.data n).hq) hp hq

end EndpointDiagonalSupply
end RadialPower.ReducedEquations
