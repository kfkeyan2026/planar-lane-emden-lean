import PaperAnnulusAxisGradient
import PaperAnnulusCriticalBracket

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

def singleShell (u v:ℝ):Set X:=(fun x:E=>fun _:Fin 1=>x) '' (closedBall 0 v ∩ {x:E|u ≤ ‖x‖})

theorem singleShell_compact (u v:ℝ):IsCompact (singleShell u v):=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).image
    (continuous_pi fun _=>continuous_id)

theorem mem_singleShell {u v:ℝ} {ξ:X}:ξ∈singleShell u v ↔ ‖ξ 0‖∈Icc u v:=by
  constructor
  · rintro ⟨x,⟨hx,hu⟩,rfl⟩
    exact ⟨hu,by simpa using hx⟩
  · intro h
    exact ⟨ξ 0,⟨by simpa using h.2,h.1⟩,funext (fun i=>congrArg ξ (Subsingleton.elim 0 i))⟩

theorem shell_admissible {r b u v:ℝ} (hru:r<u) (hvb:v<b):
    singleShell u v⊆admissibleConfigurations 1 (annulus r b):=by
  intro ξ hξ
  have hx:=mem_singleShell.mp hξ
  refine ⟨?_,fun i j hij=>(hij (Subsingleton.elim i j)).elim⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact ⟨hru.trans_le hx.1,hx.2.trans_lt hvb⟩

theorem shell_axis {u v s:ℝ} (hu:0<u) (hs:s∈Icc u v):@polygon 1 _ s∈singleShell u v:=by
  rw [mem_singleShell,polygon_norm (hu.le.trans hs.1)]
  exact hs

/-- The scalar radial stress is C1-close to the physical Robin derivative,
including its first derivative, on the fixed shell. -/
theorem shell_axis_estimate {r b u v k₀ k₁:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    (hru:r<u) (hvb:v<b) (F:EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ (singleShell u v))
    {p s:ℝ} (hp:F.P ≤ p) (κ:Icc k₀ k₁) (hs:s∈Icc u v):
    let f:=axisValue ((F.A p hp).ambientForce κ)
    let R:=radialRobin hr hrb hg
    DifferentiableAt ℝ f s ∧ |f s-deriv R s| ≤ F.C*Real.log p/p ∧
      |deriv f s-deriv (deriv R) s| ≤ F.C*Real.log p/p:=by
  intro f R
  let D:=annulusDomain r b hr hrb
  let G:X→X:=Construction.canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg
  let A:=F.A p hp
  let V:=A.ambientForce κ
  have hdom:s∈Ioo r b:=⟨hru.trans_le hs.1,hs.2.trans_lt hvb⟩
  have hx:(@polygon 1 _ s)∈F.neighborhood:=interior_subset (F.inside (shell_axis (hr.trans hru) hs))
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  have hG (ξ:X) (hy:ξ∈F.neighborhood):ContDiffAt ℝ 1 G ξ:=Construction.canonical_configuration_gradient_contDiffAt
    D.isOpen _ hg hh (by norm_num) (by norm_num) (F.admissible hy)
  have hV:ContDiffAt ℝ 1 V (polygon s):=A.ambientForce_contDiffAt κ hx
  have H:=RadialPower.ReducedC1.configurationC1Error_pointwise F.compact
    (fun _ hy=>A.ambientForce_contDiffAt κ hy) hG hx
  have hgap:=A.ambientForce_configurationC1Error κ
  have he:axisValue G=ᶠ[𝓝 s]deriv R:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds hdom)
    (fun _ ht=>axisValue_gradient hr hrb hg ht)
  refine ⟨(axisValue_hasDerivAt V (hV.differentiableAt (by norm_num))).differentiableAt,?_,?_⟩
  · rw [←he.self_of_nhds]
    change |axisProjection (V (polygon s))-axisProjection (G (polygon s))| ≤ _
    rw [←map_sub]
    exact (axisProjection_bound _).trans (H.1.trans hgap)
  · rw [←he.deriv_eq]
    exact (axisValue_derivative_bound V G (hV.differentiableAt (by norm_num))
      ((hG _ hx).differentiableAt (by norm_num))).trans (H.2.trans hgap)

end PlanarArxiv.AnnularGreen
