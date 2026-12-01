import FiniteTailOriginalUniform
import FiniteTailUniformFamily
import FiniteExpansionComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Corollary 2.13 on the very same J as Proposition 2.12. The baseline
estimates concern any actual normalized IVP solution. Parameter estimates
concern the canonical unique IVP family, with its literal identity recorded
below. Each fixed finite order has a common cutoff and constant. -/
structure FiniteTailResult {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) : Prop where
  uniform : ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
    1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
    IntegrableOn (fun t => t*powerSource p (a.v t)) (Ioi 0) ∧
    IntegrableOn (fun t => t*powerSource (κ*p) (a.u t)) (Ioi 0) ∧
    IntegrableOn (fun t => t*Real.log t*powerSource p (a.v t)) (Ioi 0) ∧
    IntegrableOn (fun t => t*Real.log t*powerSource (κ*p) (a.u t)) (Ioi 0) ∧
    ∀ r ≥ 1,
    IntegrableOn (fun t => |t*Real.log (t/r)*powerSource p (a.v t)|) (Ioi r) ∧
    IntegrableOn (fun t => |t*powerSource p (a.v t)|) (Ioi r) ∧
    IntegrableOn (fun t => |t*Real.log (t/r)*powerSource (κ*p) (a.u t)|) (Ioi r) ∧
    IntegrableOn (fun t => |t*powerSource (κ*p) (a.u t)|) (Ioi r) ∧
    |a.u r+massA a*Real.log r-tailC a|+
      |a.v r+massB a*Real.log r-tailD a| ≤ C*r^(2-m) ∧
    |deriv a.u r+massA a/r|+|deriv a.v r+massB a/r| ≤ C*r^(1-m)
  original_identity : ∀ (p κ s : ℝ) (hp : 1<p) (hq : 1<κ*p),
    let a := globalPowerSolution p (κ*p) s hp hq
    ∀ r : ℝ,
    originalValueTailU (p,(κ,s)) r=a.u r+massA a*Real.log r-tailC a ∧
    originalValueTailV (p,(κ,s)) r=a.v r+massB a*Real.log r-tailD a ∧
    originalRadialTailU (p,(κ,s)) r=deriv a.u r+massA a/r ∧
    originalRadialTailV (p,(κ,s)) r=deriv a.v r+massB a/r
  parameter_jets : ∀ N : ℕ, ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
    1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ r ≥ 1,
    ContDiffAt ℝ N (fun y => originalValueTailU y r) (p,(κ,s)) ∧
    ContDiffAt ℝ N (fun y => originalValueTailV y r) (p,(κ,s)) ∧
    ContDiffAt ℝ N (fun y => originalRadialTailU y r) (p,(κ,s)) ∧
    ContDiffAt ℝ N (fun y => originalRadialTailV y r) (p,(κ,s)) ∧
    ∀ n ≤ N,
    ‖iteratedFDeriv ℝ n (fun y => originalValueTailU y r) (p,(κ,s))‖+
      ‖iteratedFDeriv ℝ n (fun y => originalValueTailV y r) (p,(κ,s))‖ ≤ C*r^(2-m) ∧
    ‖iteratedFDeriv ℝ n (fun y => originalRadialTailU y r) (p,(κ,s))‖+
      ‖iteratedFDeriv ℝ n (fun y => originalRadialTailV y r) (p,(κ,s))‖ ≤ C*r^(1-m)

/-- All source, integral, tail and original-parameter assertions are
proved from the constructed interval and the original numerical margins. -/
theorem ExpansionParameterInterval.finite_tail_result
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) : FiniteTailResult hJ :=
  ⟨hJ.uniform_far_field hk₀ hm,original_tail_maps_eq_actual,
    hJ.uniform_original_tail_parameter_jets hk₀ hk hm⟩

/-- Full original Corollary 2.13 together with its preceding proposition,
using one and the same nontrivial compact shooting interval J. -/
theorem finite_tail_complete {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmUpper : m < min (2*(1+k₀)) (2*(1+1/k₁))) :
    ∃ l u : ℝ, ∃ hJ : ExpansionParameterInterval k₀ k₁ m l u,
      FiniteExpansionResult hJ ∧ FiniteTailResult hJ := by
  obtain ⟨l,u,hJ,hexp⟩ := finite_expansion_complete hk₀ hk hm hmUpper
  exact ⟨l,u,hJ,hexp,hJ.finite_tail_result hk₀ hk hm⟩

/-- The identical entry using the manuscript's limiting-mass margin. -/
theorem finite_tail_original_mass_margin {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmargin : ∀ κ ∈ Icc k₀ k₁,
      m < shootingMassA globalSolution (massRatioParameter globalSolution κ) ∧
      m < shootingMassB globalSolution (massRatioParameter globalSolution κ)) :
    ∃ l u : ℝ, ∃ hJ : ExpansionParameterInterval k₀ k₁ m l u,
      FiniteExpansionResult hJ ∧ FiniteTailResult hJ := by
  obtain ⟨l,u,hJ,hexp⟩ := finite_expansion_original_mass_margin hk₀ hk hm hmargin
  exact ⟨l,u,hJ,hexp,hJ.finite_tail_result hk₀ hk hm⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.finite_tail_result
#print axioms RadialPower.finite_tail_complete
#print axioms RadialPower.finite_tail_original_mass_margin
