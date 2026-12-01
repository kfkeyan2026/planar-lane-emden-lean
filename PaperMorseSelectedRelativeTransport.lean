import PaperMorseSelectedIndexUpper
import PaperMorseConstructedPath
import PaperMorseIndexTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary GroundStateEnergy Construction RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

theorem physical_fields_continuous (p:ℝ) (hp:F.P≤p):
    let hb:=D.compact.isBounded.subset subset_closure
    Continuous (fun κ=>(closedContinuousDatum hb (F.W p hp κ).u (F.W p hp κ).continuous_u,
      closedContinuousDatum hb (F.W p hp κ).v (F.W p hp κ).continuous_v)):=by
  intro hb
  let A:=F.A p hp
  let Ξ:=F.Ξ p hp
  let U:=fun κ x=>(A.d (κ,Ξ κ)).sumU x+(A.a (κ,Ξ κ)).φ x
  let V:=fun κ x=>(A.d (κ,Ξ κ)).sumV x+(A.a (κ,Ξ κ)).ψ x
  have he (κ:Icc k₀ k₁) (x:closure D.region):
      (F.W p hp κ).u x=U κ x ∧ (F.W p hp κ).v x=V κ x:=by
    have hh:=(A.a (κ,Ξ κ)).correctedClosedPair_apply x
    exact ⟨(F.physical p hp κ x).1.symm.trans hh.1,(F.physical p hp κ x).2.symm.trans hh.2⟩
  apply closed_pair_continuous_of_uniform
  intro κ₀ ε hε
  have hsel:Continuous (fun κ:Icc k₀ k₁=>(κ,Ξ κ)):=continuous_id.prodMk (F.center_continuous p hp)
  have ht:∀ᶠκ in 𝓝 κ₀,∀x∈closure D.region,
      |U κ x-U κ₀ x|+
      ‖fderivWithin ℝ (U κ) (closure D.region) x-fderivWithin ℝ (U κ₀) (closure D.region) x‖+
      (|V κ x-V κ₀ x|+
      ‖fderivWithin ℝ (V κ) (closure D.region) x-fderivWithin ℝ (V κ₀) (closure D.region) x‖)<ε:=
    hsel.continuousAt (A.solution_C1_continuous (κ₀,Ξ κ₀) ε hε)
  filter_upwards [ht] with κ hκ
  intro x
  change |(F.W p hp κ).u x-(F.W p hp κ₀).u x|+|(F.W p hp κ).v x-(F.W p hp κ₀).v x|<ε
  rw [(he κ x).1,(he κ₀ x).1,(he κ x).2,(he κ₀ x).2]
  have hh:=hκ x x.property
  linarith only [hh,norm_nonneg (fderivWithin ℝ (U κ) (closure D.region) x-
      fderivWithin ℝ (U κ₀) (closure D.region) x),
      norm_nonneg (fderivWithin ℝ (V κ) (closure D.region) x-
      fderivWithin ℝ (V κ₀) (closure D.region) x)]

theorem physicalQ_same_scalar_fields {p q:ℝ} (hp:2≤p) (hq:2≤q) (h:q=p)
    (Z:Solution D p q) (Y:Solution D p p) (hu:Z.u=Y.u) (hv:Z.v=Y.v):
    physicalQ D Z hp hq=physicalQ D Y hp hp:=by
  subst q
  cases Z
  cases Y
  cases hu
  cases hv
  rfl

theorem relative_index_from_scalar (p:ℝ) (hp:F.P≤p) (hp₂:2≤p)
    (hq:∀κ:Icc k₀ k₁,2≤(κ:ℝ)*p) (κ₀:Icc k₀ k₁) (hκ:(κ₀:ℝ)=1) (d:ℕ)
    (hd:IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D (F.scalarSolution p hp κ₀ hκ) hp₂ hp₂)) d):
    ∀κ:Icc k₀ k₁,∀basis:HilbertBasis ℕ ℝ (Energy D.isOpen),∀ᶠn in atTop,
      IsGreatest (PaperRelativeIndex.negativeDimensions
        (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
          ProjectedSchur.physicalHessian (weightV D (F.W p hp κ) hp₂) (weightU D (F.W p hp κ) (hq κ)) (z.1,z.2))) (n+d):=by
  let :PreconnectedSpace (Icc k₀ k₁):=Subtype.preconnectedSpace isPreconnected_Icc
  have hbase:IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D (F.W p hp κ₀) hp₂ (hq κ₀))) d:=by
    rw [physicalQ_same_scalar_fields hp₂ (hq κ₀) (by rw [hκ,one_mul]) (F.W p hp κ₀)
      (F.scalarSolution p hp κ₀ hκ) rfl rfl]
    exact hd
  have hf:=F.physical_fields_continuous p hp
  intro κ basis
  exact actual_connected_basis_index_of_base D hg (fun _:Icc k₀ k₁=>p) (fun t=>(t:ℝ)*p)
    (fun _=>hp₂) hq continuous_const (continuous_subtype_val.mul_const _) (F.W p hp) hf.fst hf.snd
    (F.ndeg p hp) κ₀ hbase basis κ

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
