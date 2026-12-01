import PaperBranchActualFamily
import PaperMorseScalarTangentBounds
import UniqueReducedZeroTransportCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal ContDiff BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy RadialPower RadialPower.ReducedEquations
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

def scalarSolution (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1):Solution D p p:= {
  F.W p hp κ with equation_v:=fun x hx=>by simpa only [hκ,one_mul] using (F.W p hp κ).equation_v x hx }

theorem scalar_fields (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1):
    let Z:=F.scalarSolution p hp κ hκ
    let t:=(κ,F.Ξ p hp κ)
    (∀x∈D.region,Z.u x=((F.A p hp).d t).sumU x+((F.A p hp).a t).φ x ∧
      Z.v x=((F.A p hp).d t).sumV x+((F.A p hp).a t).ψ x) ∧
    EqOn Z.u ((F.B p hp).correctedU t) (closure D.region) ∧
    EqOn Z.v ((F.B p hp).correctedV t) (closure D.region):=by
  intro Z t
  refine ⟨?_,F.fields p hp κ⟩
  intro x hx
  let y:closure D.region:=⟨x,subset_closure hx⟩
  have h:=F.physical p hp κ y
  have h':=((F.A p hp).a t).correctedClosedPair_apply y
  exact ⟨h.1.symm.trans h'.1,h.2.symm.trans h'.2⟩

theorem center_tendsto {p:ℕ→ℝ} (hp:∀n,F.P≤p n) (hpt:Tendsto p atTop atTop) (κ:Icc k₀ k₁):
    Tendsto (fun n=>(F.Ξ (p n) (hp n) κ:Fin N→E)) atTop (𝓝 a):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Q,_,hQ⟩:=F.center_limit ε hε
  filter_upwards [hpt.eventually_ge_atTop Q] with n hn using
    (by simpa only [dist_eq_norm] using hQ (p n) (hp n) hn κ)

theorem cutoff_two : ContDiff ℝ 2 F.χ:=
  F.cutoffSmooth.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))

theorem tangent_family {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁):
    ∃G:(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ),
    ∃P:ℝ,∀p (hp:F.P≤p),P≤p→Nonempty (NondegenerateActualFamily (F.A p hp) G F.cutoff_two):=by
  let hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨G,_,hG⟩:=Construction.exists_compact_dirichlet_operator_graph D.isOpen hb hg
  obtain ⟨hR,hρ,hH,hCg,hM,_,_⟩:=F.constants
  obtain ⟨hm,hσ,hσ₂,hη,hη₁,hηm⟩:=F.parameters
  obtain ⟨P,_,hT⟩:=chosen_reduced_family_nondegenerate_data (C:=F.Cforce)
    D.isOpen hb hg hholder hα hα₁ F.interval hk₀ hk hm hρ hH hCg.le hM
    (isCompact_closedBall a F.R) F.admissible F.inside F.separate hσ hσ₂ hη hη₁ hηm
    (fun s=>by rw [abs_of_nonneg (F.cutoffRange s).1];exact (F.cutoffRange s).2)
    F.cutoff_two F.cutoffNear F.cutoffOne (fun s hs=>F.cutoffZero s (by linarith)) G hG
  exact ⟨G,P,fun p hp h=>hT p h (F.A p hp)⟩

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
