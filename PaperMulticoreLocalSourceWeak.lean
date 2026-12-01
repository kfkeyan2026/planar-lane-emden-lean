import PaperMulticoreTightData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The common source limits belong to the very same local sequence;
the equality is obtained from its literal solution and exponent fields. -/
theorem TightPeakLimit.local_source_weak {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) :
    let s := T.localSequence
    Tendsto (fun n=>Real.toNNReal (P (s.p n) (s.q n)) •
      domainPowerClosureFinite D (s.solution n).v (s.solution n).continuous_v (s.p n) (s.p_pos n))
      atTop (𝓝 T.sourceV) ∧
    Tendsto (fun n=>Real.toNNReal (P (s.p n) (s.q n)) •
      domainPowerClosureFinite D (s.solution n).u (s.solution n).continuous_u (s.q n) (s.q_pos n))
      atTop (𝓝 T.sourceU) := by
  dsimp only
  constructor
  · convert T.source.weakV using 1
    funext n
    congr 1
    · rw [T.p_eq,T.q_eq]
    · simp only [domainPowerClosureFinite,T.solutionV_eq,T.p_eq,Function.comp_apply]
  · convert T.source.weakU using 1
    funext n
    congr 1
    · rw [T.p_eq,T.q_eq]
    · simp only [domainPowerClosureFinite,T.solutionU_eq,T.q_eq,Function.comp_apply]

end PlanarArxiv.Multicore
