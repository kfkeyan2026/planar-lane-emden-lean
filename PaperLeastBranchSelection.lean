import PaperBranchSequenceIdentification
import PaperRobinCompactMinima
import PaperGroundStatePhysicalConclusion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology
namespace PlanarArxiv.GroundStateBranches
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.NormalizedBoundary
open Concentration BranchSeparation GroundStateEnergy
local notation "Plane" => PlanarPDE.Plane

theorem sameFields_energy {D:Domain} {p q:ℝ} {U V:Solution D p q} (h:sameFields U V) :
    solutionEnergy U=solutionEnergy V := by
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro x hx
  have hu:U.u=ᶠ[𝓝 x]V.u:=Filter.mem_of_superset (D.isOpen.mem_nhds hx) (fun _ hy=>h.1 (subset_closure hy))
  have hv:U.v=ᶠ[𝓝 x]V.v:=Filter.mem_of_superset (D.isOpen.mem_nhds hx) (fun _ hy=>h.2 (subset_closure hy))
  simp only [DeGiorgi.smoothGradField,hu.fderiv_eq,hv.fderiv_eq]

theorem sameFields_nondegeneracy {D:Domain} {p q:ℝ} {U V:Solution D p q} (h:sameFields U V)
    (hV:ClassicalNondegenerate D V) : ClassicalNondegenerate D U := by
  intro f g hfc hgc hf hg hfb hgb he
  apply hV f g hfc hgc hf hg hfb hgb
  intro x hx
  rw [←h.2 (subset_closure hx),←h.1 (subset_closure hx)]
  exact he x hx

/-- Once every least-energy solution has been identified on a specified
list of actual branches, exactly the energy minimizers on that list are
the least-energy solutions; equality of physical fields is on the closure. -/
theorem least_energy_branch_selection (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {p q:ℝ} (hp:2≤p) (hq:2≤q) {ι:Type*} (W:ι→Solution D p q)
    (hclass:∀Z:Solution D p q,IsLeastEnergy Z→∃i,sameFields Z (W i)) :
    (∃i,solutionEnergy (W i)=minimumEnergy D p q) ∧
    (∀Z:Solution D p q,IsLeastEnergy Z ↔ ∃i,sameFields Z (W i) ∧
      IsLeast (range (fun j=>solutionEnergy (W j))) (solutionEnergy (W i))) ∧
    (∀Z:Solution D p q,IsLeastEnergy Z→(∀i,ClassicalNondegenerate D (W i))→ClassicalNondegenerate D Z) := by
  obtain ⟨Z₀,h₀,_⟩:=GreenOperator.least_energy_attained D hg hp hq hconn
  obtain ⟨i₀,hW⟩:=hclass Z₀ h₀
  have he:=sameFields_energy hW
  refine ⟨⟨i₀,he.symm.trans (minimumEnergy_eq_of_isLeastEnergy D hg hconn hp hq Z₀ h₀).symm⟩,?_,?_⟩
  · intro Z
    constructor
    · intro h
      obtain ⟨i,hi⟩:=hclass Z h
      refine ⟨i,hi,mem_range_self i,?_⟩
      rintro _ ⟨j,rfl⟩
      exact (sameFields_energy hi).symm.le.trans (h (W j))
    · rintro ⟨i,hi,hmin⟩ V
      exact (sameFields_energy hi).le.trans ((hmin.2 (mem_range_self i₀)).trans (he.symm.le.trans (h₀ V)))
  · intro Z h hnd
    obtain ⟨i,hi⟩:=hclass Z h
    exact sameFields_nondegeneracy hi (hnd i)

theorem unique_least_energy_fields (D:Domain)
    {p q:ℝ} (W:Solution D p q) (hclass:∀Z:Solution D p q,IsLeastEnergy Z→sameFields Z W)
    {U V:Solution D p q} (hU:IsLeastEnergy U) (hV:IsLeastEnergy V) : sameFields U V := by
  obtain ⟨hu,hv⟩:=hclass U hU
  obtain ⟨hu',hv'⟩:=hclass V hV
  exact ⟨hu.trans hu'.symm,hv.trans hv'.symm⟩

end PlanarArxiv.GroundStateBranches
