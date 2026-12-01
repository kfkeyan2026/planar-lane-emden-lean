import PaperUniqueReducedZeroFamilyAPI
import PaperVectorCircleLimit
import ReducedForceLocalCongruence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower RadialPower.ReducedEquations
local notation "Plane" => PlanarPDE.Plane

/-- Equality with an actual positive solution forces the literal reduced
force to vanish. It is not an extra condition on competing representations. -/
theorem same_fields_ambient_force_zero {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x} {N:ℕ}
    {k₀ k₁ ρ H Cg m η Ccorr Cforce p q:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (hp:0<p) (hq:0<q) (hρ:0<ρ)
    (hinside:∀x∈K,∀i,ball (x i) (4*ρ)⊆D.region)
    (A:ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (κ:Icc k₀ k₁) (hqp:q=(κ:ℝ)*p) (β:K) (Z:Solution D p q)
    (hu:EqOn Z.u (A.uf κ β) (closure D.region))
    (hv:EqOn Z.v (A.vf κ β) (closure D.region)) : A.ambientForce κ β=0 := by
  have hball (i):closedBall (β.val i) (3*ρ)⊆D.region:=
    (closedBall_subset_ball (by linarith)).trans (hinside β β.property i)
  have hf (i):nonlinearForce p q (A.uf κ β) (A.vf κ β) (β.val i) (3*ρ)=0:=by
    rw [←nonlinearForce_congr_on_open D.isOpen (hu.mono subset_closure)
      (hv.mono subset_closure) (fun θ=>hball i (circlePoint_mem_closedBall _ (by positivity) θ))]
    exact Concentration.solution_vector_pohozaev_zero D hp hq Z (by positivity) (hball i)
  funext i
  change _ • (p^2 • nonlinearForce p ((κ:ℝ)*p) (A.uf κ β) (A.vf κ β) (β.val i) (3*ρ))=0
  rw [←hqp,hf i,smul_zero,smul_zero]

end PlanarArxiv.Multicore
