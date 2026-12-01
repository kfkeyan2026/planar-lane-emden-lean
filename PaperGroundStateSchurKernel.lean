import PaperGroundStateClassicalKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex
open ProjectedSchur
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Schur kernel injects into the true coupled energy kernel by
undoing the positive-block elimination. -/
theorem schur_kernel_zero_of_coupled (A B:H→L[ℝ]H)
    (hA:∀x,0≤ inner ℝ (A x) x) (hB:∀x,0≤ inner ℝ (B x) x)
    (hker:∀u v:H,u=A v→v=B u→u=0 ∧v=0):
    ∀s,schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) s=0→s=0:=by
  intro s hs
  let C:=(1/2:ℝ) • (A+B)
  let D:=(1/2:ℝ) • (B-A)
  let z:=Ring.inverse (1+C) (D s)
  have hz:z+C z=D s:=positive_inverse_equation C (average_nonneg A B hA hB) (D s)
  have hs':s-C s+D z=0:=hs
  have hAv:s-z=A (s+z):=by
    apply sub_eq_zero.mp
    have he:(s-z)-A (s+z)=(s-C s+D z)-(z+C z-D s):=by
      simp only[C,D,smul_apply,add_apply,sub_apply,map_add]
      module
    rw[he,hs',sub_eq_zero.mpr hz,sub_self]
  have hBu:s+z=B (s-z):=by
    apply sub_eq_zero.mp
    have he:(s+z)-B (s-z)=(s-C s+D z)+(z+C z-D s):=by
      simp only[C,D,smul_apply,add_apply,sub_apply,map_sub]
      module
    rw[he,hs',sub_eq_zero.mpr hz,add_zero]
  obtain ⟨h1,h2⟩:=hker (s-z) (s+z) hAv hBu
  have hsum:(2:ℝ) • s=0:=by
    calc
      _=(s-z)+(s+z):=by module
      _=0:=by rw[h1,h2,add_zero]
  exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)

end PlanarArxiv.GroundStateIndex
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary GroundStateIndex

theorem actual_schur_kernel_zero (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℝ} (hp:2≤p) (hq:2≤q) (Z:Solution D p q) (hker:ClassicalNondegenerate D Z):
    ∀s,ProjectedSchur.schur ((1/2:ℝ) • (weightV D Z hp+weightU D Z hq))
      ((1/2:ℝ) • (weightU D Z hq-weightV D Z hp)) s=0→s=0:=by
  apply schur_kernel_zero_of_coupled _ _ (weights_nonnegative D Z hp hq).1
    (weights_nonnegative D Z hp hq).2
  intro u v hu hv
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have hPu:=weightV_poisson D Z hp v
  have hPv:=weightU_poisson D Z hq u
  rw[←hu] at hPu
  rw[←hv] at hPv
  obtain ⟨hU,hV⟩:=classical_nondegenerate_weak_kernel D hg hp hq Z hker hPu hPv
  exact ⟨valueMap_zero_of_ae_zero D u hU,valueMap_zero_of_ae_zero D v hV⟩

end PlanarArxiv.GroundStateEnergy
