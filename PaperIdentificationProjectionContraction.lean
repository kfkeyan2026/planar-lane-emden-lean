import PaperClassicalGreenIdentity
import PaperConstructionHarmonicLift
import MatchingGreenMaximumContraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

theorem green_projection_eq_sub_harmonicLift (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {u f:Plane→ℝ} (hu:ContinuousOn u (closure D.region))
    (hu2:∀x∈D.region,ContDiffAt ℝ 2 u x)
    (hf:ContinuousOn f (closure D.region))
    (hP:∀x∈D.region,-Laplacian.laplacian u x=f x) :
    EqOn (GreenOperator.potential D hg f)
      (fun x=>u x-harmonicLift D.isOpen (D.compact.isBounded.subset subset_closure) hg u x)
      (closure D.region) := by
  let H:=harmonicLift D.isOpen (D.compact.isBounded.subset subset_closure) hg u
  obtain ⟨hc,hh,hb⟩:=harmonicLift_spec D.isOpen (D.compact.isBounded.subset subset_closure) hg
    (hu.mono frontier_subset_closure)
  apply EqOn.symm
  apply GreenOperator.classical_green_identity D hg hf (hu.sub hc)
  · intro x hx
    simp only [Pi.sub_apply,hb hx,sub_self]
  · intro x hx
    exact (hu2 x hx).sub (hh x hx).1
  · intro x hx
    change -Laplacian.laplacian (u-H) x=f x
    rw [(hu2 x hx).laplacian_sub (hh x hx).1]
    have he:Laplacian.laplacian H x=0:=(hh x hx).2.eq_of_nhds
    rw [he,sub_zero]
    exact hP x hx

/-- Dirichlet projection is bounded by twice the physical uniform norm
of the unprojected cell difference. Only C2 inside and continuity on the
original closed domain are needed. -/
theorem green_projection_difference_bound (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {u v f g:Plane→ℝ}
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    (hu2:∀x∈D.region,ContDiffAt ℝ 2 u x) (hv2:∀x∈D.region,ContDiffAt ℝ 2 v x)
    (hf:ContinuousOn f (closure D.region)) (hgc:ContinuousOn g (closure D.region))
    (hPu:∀x∈D.region,-Laplacian.laplacian u x=f x)
    (hPv:∀x∈D.region,-Laplacian.laplacian v x=g x)
    {M:ℝ} (hM:∀x∈closure D.region,|u x-v x|≤M) :
    ∀x∈closure D.region,|GreenOperator.potential D hg f x-GreenOperator.potential D hg g x|≤2*M := by
  let H:=harmonicLift D.isOpen (D.compact.isBounded.subset subset_closure) hg u
  let J:=harmonicLift D.isOpen (D.compact.isBounded.subset subset_closure) hg v
  obtain ⟨hc,hh,hb⟩:=harmonicLift_spec D.isOpen (D.compact.isBounded.subset subset_closure) hg
    (hu.mono frontier_subset_closure)
  obtain ⟨jc,jh,jb⟩:=harmonicLift_spec D.isOpen (D.compact.isBounded.subset subset_closure) hg
    (hv.mono frontier_subset_closure)
  have hbound:∀x∈closure D.region,|H x-J x|≤M:=by
    apply RadialPower.MatchingGreen.harmonic_norm_le_boundary D.isOpen
      (D.compact.isBounded.subset subset_closure) (hc.sub jc)
      (fun x hx=>(hh x hx).sub (jh x hx))
    intro x hx
    change |H x-J x|≤M
    exact (show H x=u x from hb hx) ▸ (show J x=v x from jb hx) ▸ hM x (frontier_subset_closure hx)
  intro x hx
  rw [green_projection_eq_sub_harmonicLift D hg hu hu2 hf hPu hx,
    green_projection_eq_sub_harmonicLift D hg hv hv2 hgc hPv hx]
  change |(u x-H x)-(v x-J x)|≤2*M
  have he:(u x-H x)-(v x-J x)=(u x-v x)-(H x-J x):=by ring
  rw [he]
  have ht:|(u x-v x)-(H x-J x)|≤|u x-v x|+|H x-J x|:=by
    simpa only [Real.norm_eq_abs] using norm_sub_le (u x-v x) (H x-J x)
  exact ht.trans (by linarith [hM x hx,hbound x hx])

end PlanarArxiv.Multicore
