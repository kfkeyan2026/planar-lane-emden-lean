import PaperAnnulusSimpleZero
import PaperAnnulusRotationPaths

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped ContDiff Topology NNReal RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E

theorem rotated_axis_mem {u v s:ℝ} (hu:0<u) (hs:s∈Icc u v) (θ:ℝ):
    rotatedCenter θ (polygon s)∈singleShell u v:=by
  rw [mem_singleShell]
  change ‖planeRotation θ (polygon s (0:Fin 1))‖∈Icc u v
  rwa [(planeRotation θ).norm_map,polygon_norm (hu.le.trans hs.1)]

theorem shell_force_on_orbit {r b u v k₀ k₁:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    (hru:r<u) (hvb:v<b) (F:EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ (singleShell u v))
    {p s:ℝ} (hp:F.P ≤ p) (κ:Icc k₀ k₁) (hs:s∈Icc u v) (θ:ℝ):
    let V:=(F.A p hp).ambientForce κ
    ∀i,V (rotatedCenter θ (polygon s)) i=axisValue V s • planeRotation θ (polygonDirection i):=by
  intro V
  have hshell:=shell_axis (hr.trans hru) hs
  let x:F.neighborhood:=⟨polygon s,interior_subset (F.inside hshell)⟩
  let y:F.neighborhood:=⟨rotatedCenter θ (polygon s),interior_subset (F.inside (rotated_axis_mem (hr.trans hru) hs θ))⟩
  have he:=(F.equivariant p hp κ x y (planeRotation θ) (Equiv.refl _) (annulus_rotation r b θ) (fun _=>rfl)).2.2
  have hrad:=(polygon_scalar_force hr hrb hg F hp κ ⟨hru.trans_le hs.1,hs.2.trans_lt hvb⟩ x.property).1
  have hvalue:axisValue V s=(V (polygon s) 0) 0:=by
    change inner ℝ (polygonDirection _) (V (polygon s) 0)=_
    have h:(V (polygon s) 0)=((V (polygon s) 0) 0) • polygonDirection 0:=hrad 0
    conv_lhs => rw [h]
    simp [real_inner_smul_right,direction_norm]
  intro i
  calc
    _=planeRotation θ (V (polygon s) i):=he i
    _=_:=by
      have hi:V (polygon s) i=(V (polygon s) 0) 0 • polygonDirection i:=hrad i
      rw [hvalue,hi,map_smul]

structure ShellBranch {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (k₀ k₁:ℝ) where
  critical : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  radii : r<u ∧ u<critical ∧ critical<v ∧ v<b
  slope : 0<d
  critical_unique : ∀t∈Ioo r b,deriv (radialRobin hr hrb hg) t=0 ↔ t=critical
  family : EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ (singleShell u v)
  threshold : ℝ
  large : family.P ≤ threshold
  radius : (p:ℝ)→threshold ≤ p→Icc k₀ k₁→Ioo u v
  simple : ∀p hp κ,
    let f:=axisValue ((family.A p (large.trans hp)).ambientForce κ)
    let s:=(radius p hp κ).val
    f s=0 ∧ d ≤ deriv f s ∧ ∀t∈Icc u v,f t=0 ↔ t=s

theorem shell_branch_exists_with_cutoff {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀ ≤ k₁):∃S:ShellBranch hr hrb hg k₀ k₁,ContDiff ℝ ∞ S.family.χ:=by
  classical
  obtain ⟨a,u,v,d,hru,hua,hav,hvb,hd,_hz,ha,hu,hv,hb⟩:=critical_radial_bracket hr hrb hg
  let D:=annulusDomain r b hr hrb
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  obtain ⟨F,hχ⟩:=equivariant_family_exists_with_cutoff D hg hh (by norm_num) (by norm_num) (annulus_preconnected hr) hk₀ hk
    (singleShell_compact u v) (shell_admissible hru hvb)
  obtain ⟨T,hT,hzero⟩:=shell_simple_zero hr hrb hg hru (hua.trans hav) hvb hd hu hv hb F
  let hz p (hp:T ≤ p) (κ:Icc k₀ k₁):=hzero p (hT.trans hp) hp κ
  exact ⟨⟨a,u,v,d/2,⟨hru,hua,hav,hvb⟩,half_pos hd,ha,F,T,hT,
    fun p hp κ=>⟨(hz p hp κ).choose,(hz p hp κ).choose_spec.1⟩,fun p hp κ=>(hz p hp κ).choose_spec.2⟩,hχ⟩

theorem shell_branch_exists {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀ ≤ k₁):Nonempty (ShellBranch hr hrb hg k₀ k₁):=by
  obtain ⟨S,_⟩:=shell_branch_exists_with_cutoff hr hrb hg hk₀ hk
  exact ⟨S⟩

theorem ShellBranch.zeros {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x} (S:ShellBranch hr hrb hg k₀ k₁)
    {p:ℝ} (hp:S.threshold ≤ p) (κ:Icc k₀ k₁) {ξ:X} (hx:ξ∈singleShell S.u S.v):
    (S.family.A p (S.large.trans hp)).ambientForce κ ξ=0 ↔ ‖ξ 0‖=(S.radius p hp κ).val:=by
  let V:=(S.family.A p (S.large.trans hp)).ambientForce κ
  let t:=‖ξ 0‖
  obtain ⟨θ,hθ⟩:=rotation_of_axis ξ
  have h:=shell_force_on_orbit hr hrb hg S.radii.1 S.radii.2.2.2 S.family (S.large.trans hp) κ
    (mem_singleShell.mp hx) θ
  rw [hθ] at h
  have hh:= (S.simple p hp κ).2.2 t (mem_singleShell.mp hx)
  refine ⟨fun hz=>hh.mp ?_,fun he=>?_⟩
  · have hb:=congrArg norm (h 0)
    rw [hz] at hb
    simpa [V,t,norm_smul,direction_norm] using hb.symm
  · funext i
    change V ξ i=(0:E)
    rw [show V ξ i=_ from h i,hh.mpr he,zero_smul]

end PlanarArxiv.AnnularGreen
