import NonlinearActualFamily
import ReducedActualForceLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A single actual matched nonlinear branch, retaining its original closed
representatives and common multiplier. No force estimate or continuity of
the force is included among the data. -/
structure ActualReducedFamily {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg m η M Cc p:ℝ) (χ:ℝ→ℝ) (K:Set (Fin N→E)) where
  d:(Icc k₀ k₁ × K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K
  hdp:∀t,(d t).p=p
  hdk:∀t,(d t).κ=t.1
  hdx:∀t,(d t).ξ=t.2
  htube:∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
    (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1
  z:(Icc k₀ k₁ × K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)
  c:(Icc k₀ k₁ × K)→(Fin N×Fin 2→ℝ)
  zContinuous:Continuous z
  cContinuous:Continuous c
  solution:∀t,
    let F:=-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
      (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
    (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
      (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t)
  small:∀t,‖z t‖ ≤ M*(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η
  multiplierSmall:∀t,(∑j,|c t j|) ≤ Cc*(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η/(d t).p
  zC1:∀t,ContDiffOn ℝ 1 (closedDatumExtension (z t).1) (closure Ω) ∧
    ContDiffOn ℝ 1 (closedDatumExtension (z t).2) (closure Ω)
  zC1continuous:∀t₀:Icc k₀ k₁ × K,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
    |closedDatumExtension (z t).1 x-closedDatumExtension (z t₀).1 x|+
    ‖fderivWithin ℝ (closedDatumExtension (z t).1) (closure Ω) x-
      fderivWithin ℝ (closedDatumExtension (z t₀).1) (closure Ω) x‖+
    (|closedDatumExtension (z t).2 x-closedDatumExtension (z t₀).2 x|+
    ‖fderivWithin ℝ (closedDatumExtension (z t).2) (closure Ω) x-
      fderivWithin ℝ (closedDatumExtension (z t₀).2) (closure Ω) x‖)<ε

namespace ActualReducedFamily
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η M Cc p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}

def correctedU (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (t:Icc k₀ k₁ × K) (x:E):ℝ := (a.d t).sumU x+closedDatumExtension (a.z t).1 x
def correctedV (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (t:Icc k₀ k₁ × K) (x:E):ℝ := (a.d t).sumV x+closedDatumExtension (a.z t).2 x
def force (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (t:Icc k₀ k₁ × K) (i:Fin N):E :=
  nonlinearForce p ((t.1:ℝ)*p) (a.correctedU t) (a.correctedV t) ((t.2:Fin N→E) i) (3*ρ)
def normalizedForce (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (t:Icc k₀ k₁ × K) (i:Fin N):E :=
  (p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) • a.force t i

def toCorrection (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (hχ:Continuous χ) (t:Icc k₀ k₁ × K) :
    ActualNonlinearCorrection (a.d t) χ η (max (2*M) Cc) := by
  let ε:ℝ:=(Real.exp (-((a.d t).p*concentrationRate (a.d t).κ)))^η
  have hε:0 ≤ ε:=Real.rpow_nonneg (Real.exp_pos _).le _
  have hp:0 < (a.d t).p:=by linarith [(a.d t).hp]
  have hzs:‖(a.z t).1‖+‖(a.z t).2‖ ≤ max (2*M) Cc*ε:=by
    have hsum:‖(a.z t).1‖+‖(a.z t).2‖ ≤ 2*M*ε:=by
      have :=norm_fst_le (a.z t)
      have :=norm_snd_le (a.z t)
      have hh:=a.small t
      change ‖a.z t‖ ≤ M*ε at hh
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  have hcs:(∑j,|a.c t j|) ≤ max (2*M) Cc*ε/(a.d t).p:=
    (a.multiplierSmall t).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε) hp.le)
  exact closedSolutionCorrection (a.d t) hχ (a.z t) (a.c t) (a.solution t) hzs hcs

end ActualReducedFamily
end RadialPower.ReducedEquations
