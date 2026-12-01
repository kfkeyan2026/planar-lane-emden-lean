import PaperAnnulusPolygonForceZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E

def axisProjection:X→L[ℝ]ℝ:=
  (innerSL ℝ (polygonDirection (0:Fin 1))).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 1=>E) 0)

theorem axisProjection_bound (w:X):|axisProjection w| ≤ ‖w‖:=by
  change |inner ℝ (polygonDirection (0:Fin 1)) (w 0)| ≤ ‖w‖
  exact (abs_real_inner_le_norm _ _).trans (by simpa only [direction_norm,one_mul] using norm_le_pi_norm w 0)

def axisValue (f:X→X) (s:ℝ):ℝ:=axisProjection (f (polygon s))

theorem axisValue_hasDerivAt (f:X→X) {s:ℝ} (hf:DifferentiableAt ℝ f (polygon s)):
    HasDerivAt (axisValue f) (axisProjection (fderiv ℝ f (polygon s) polygonDirection)) s:=by
  have hp:HasDerivAt (@polygon 1 _) (@polygonDirection 1 _) s:=by
    convert! (hasDerivAt_id s).smul_const (@polygonDirection 1 _) using 1
    simp only [one_smul]
  exact axisProjection.hasFDerivAt.comp_hasDerivAt s (hf.hasFDerivAt.comp_hasDerivAt s hp)

theorem axisValue_derivative_bound (f g:X→X) {s:ℝ}
    (hf:DifferentiableAt ℝ f (polygon s)) (hg:DifferentiableAt ℝ g (polygon s)):
    |deriv (axisValue f) s-deriv (axisValue g) s| ≤ ‖fderiv ℝ f (polygon s)-fderiv ℝ g (polygon s)‖:=by
  rw [(axisValue_hasDerivAt f hf).deriv,(axisValue_hasDerivAt g hg).deriv,←map_sub]
  let L:=fderiv ℝ f (polygon s)-fderiv ℝ g (polygon s)
  have hd:‖(@polygonDirection 1 _)‖ ≤ 1:=by
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i=>(direction_norm i).le)
  exact (axisProjection_bound _).trans ((L.le_opNorm _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (norm_nonneg L)))

theorem singleton_polygon_potential {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {s:ℝ} (hs:s∈Ioo r b):
    polygonPotential (k:=1) (annulusDomain r b hr hrb) hg s=radialRobin hr hrb hg s:=by
  have H:=robin_eq_logRadius hr hrb hg (polygon_mem hr hs (0:Fin 1))
  rw [polygon_norm (hr.trans hs.1).le] at H
  simpa [polygonPotential,configurationPhi,radialRobin] using H

theorem axisValue_gradient {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {s:ℝ} (hs:s∈Ioo r b):
    let D:=annulusDomain r b hr hrb
    axisValue (Construction.canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg) s=
      deriv (radialRobin hr hrb hg) s:=by
  intro D
  have H:=polygon_gradient_pairing (k:=1) hr hrb hg hs
  have he:(polygonPotential (k:=1) D hg)=ᶠ[𝓝 s] radialRobin hr hrb hg:=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun _ ht=>singleton_polygon_potential hr hrb hg ht)
  rw [←he.deriv_eq]
  simpa [axisValue,axisProjection,real_inner_comm] using H

end PlanarArxiv.AnnularGreen
