import PaperMulticoreTightData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.KnownEntire
open RadialShooting RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- The normalized v maximum fixes the center and scale. The prescribed
mass ratio then identifies the actual entire limit with the manuscript's
canonical shooting profile. -/
theorem TightPeakLimit.canonical_profile {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) :
    (T.U=fun x=>(globalSolution (massRatioParameter globalSolution T.κ)).u ‖x‖) ∧
    (T.V=fun x=>(globalSolution (massRatioParameter globalSolution T.κ)).v ‖x‖) := by
  have hrad := (finite_mass_limit_centered_at_origin T.smoothU T.smoothV T.equationU
    T.equationV T.integrableU T.integrableV T.originV T.maximumV).1
  let S : PlanarEntireSolution := {
    u := T.U
    v := T.V
    smooth_u := T.smoothU
    smooth_v := T.smoothV
    radial_u := fun x y h=>(hrad x y h).1
    radial_v := fun x y h=>(hrad x y h).2
    equation_u := T.equationU
    equation_v := T.equationV }
  have hA : S.massA=2*(1+T.κ) := by
    change (1/(2*Real.pi))*(∫x,Real.exp (T.V x))=_
    have hh := T.necessary.mass_u
    change (∫x,Real.exp (T.V x))/(2*Real.pi)=_ at hh
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hh
  have hB : S.massB=2*(1+T.κ⁻¹) := by
    change (1/(2*Real.pi))*(∫x,Real.exp (T.U x))=_
    have hh := T.necessary.mass_v
    change (∫x,Real.exp (T.U x))/(2*Real.pi)=_ at hh
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hh
  have hratio : S.massA/S.massB=T.κ := by
    rw [hA,hB]
    have hk := T.ratio_pos
    field_simp [hk.ne',ne_of_gt (show 0<1+T.κ⁻¹ by positivity)]
    ring
  have h := (S.normalized_unique ⟨T.integrableU,T.integrableV⟩ T.originV hratio).2
  exact ⟨funext fun x=>(h x).1,funext fun x=>(h x).2⟩

end PlanarArxiv.Multicore
