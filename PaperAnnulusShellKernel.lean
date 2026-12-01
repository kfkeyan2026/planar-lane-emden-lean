import PaperAnnulusShellBranch
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E

theorem kernel_line (L:X→L[ℝ]X) {w:X} (hw:w≠0) (hz:L w=0) (hL:L≠0):
    LinearMap.ker L.toLinearMap=Submodule.span ℝ {w} ∧ Module.finrank ℝ (LinearMap.ker L.toLinearMap)=1:=by
  have hh:LinearMap.ker L.toLinearMap≠⊤:=by
    intro ht
    have he:=LinearMap.ker_eq_top.mp ht
    exact hL (ContinuousLinearMap.ext fun x=>DFunLike.congr_fun he x)
  have hdim:Module.finrank ℝ X=2:=by simp [Module.finrank_pi_fintype]
  have hlt:=Submodule.finrank_lt hh
  have h₁:=finrank_span_singleton (K:=ℝ) hw
  have hle:Submodule.span ℝ {w} ≤ LinearMap.ker L.toLinearMap:=Submodule.span_le.mpr (by simpa using hz)
  have he:=Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨he.symm,he ▸ h₁⟩

theorem rotated_polygon_eq_smul (θ t:ℝ):rotatedCenter θ (polygon t)=t • rotatedCenter θ polygonDirection:=by
  funext i
  exact (planeRotation θ).map_smul t (polygonDirection i)

variable {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

theorem ShellBranch.radial_derivative (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} (hp:S.threshold ≤ p)
    (κ:Icc k₀ k₁) (θ:ℝ):
    let V:=(S.family.A p (S.large.trans hp)).ambientForce κ
    let s:=(S.radius p hp κ).val
    let d:=rotatedCenter θ polygonDirection
    fderiv ℝ V (rotatedCenter θ (polygon s)) d=deriv (axisValue V) s • d:=by
  intro V s d
  let γ (t:ℝ):=rotatedCenter θ (polygon t)
  have hs:s∈Ioo S.u S.v:=(S.radius p hp κ).property
  have hx:γ s∈S.family.neighborhood:=interior_subset (S.family.inside
    (rotated_axis_mem (hr.trans S.radii.1) ⟨hs.1.le,hs.2.le⟩ θ))
  have hγ:HasDerivAt γ d s:=by
    have he:γ=(fun t:ℝ=>t • d):=funext (rotated_polygon_eq_smul θ)
    rw [he]
    convert! (hasDerivAt_id s).smul_const d using 1
    simp only [one_smul]
  have hd:=((S.family.A p (S.large.trans hp)).ambientForce_contDiffAt κ hx).differentiableAt (by norm_num)
  have hchain:=hd.hasFDerivAt.comp_hasDerivAt s hγ
  have hf:=(shell_axis_estimate hr hrb hg S.radii.1 S.radii.2.2.2 S.family (S.large.trans hp) κ
    ⟨hs.1.le,hs.2.le⟩).1
  have he:(V∘γ)=ᶠ[𝓝 s](fun t=>axisValue V t • d):=by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact funext (shell_force_on_orbit hr hrb hg S.radii.1 S.radii.2.2.2 S.family (S.large.trans hp) κ
      ⟨ht.1.le,ht.2.le⟩ θ)
  exact hchain.unique ((hf.hasDerivAt.smul_const d).congr_of_eventuallyEq he)

theorem ShellBranch.reduced_kernel (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} (hp:S.threshold ≤ p)
    (κ:Icc k₀ k₁) {ξ:X} (hx:ξ∈singleShell S.u S.v) (hz:(S.family.A p (S.large.trans hp)).ambientForce κ ξ=0):
    let V:=(S.family.A p (S.large.trans hp)).ambientForce κ
    LinearMap.ker (fderiv ℝ V ξ).toLinearMap=Submodule.span ℝ {rotationTangent ξ} ∧
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ V ξ).toLinearMap)=1:=by
  intro V
  let s:=(S.radius p hp κ).val
  have hnorm:‖ξ 0‖=s:=(S.zeros hp κ hx).mp hz
  have hxpos:0<‖ξ 0‖:=(hr.trans S.radii.1).trans_le (mem_singleShell.mp hx).1
  apply kernel_line _ (rotationTangent_ne hxpos)
  · have hr0:=rotatedCenter_hasDerivAt ξ
    have hV:=((S.family.A p (S.large.trans hp)).ambientForce_contDiffAt κ (interior_subset (S.family.inside hx))).differentiableAt
      (by norm_num)
    have hbase:DifferentiableAt ℝ V (rotatedCenter 0 ξ):=by rwa [rotatedCenter_zero]
    have hchain:=hbase.hasFDerivAt.comp_hasDerivAt 0 hr0
    have hfun:(fun t:ℝ=>V (rotatedCenter t ξ))=(fun _=>0):=by
      funext θ
      have hn:‖(rotatedCenter θ ξ) 0‖=‖ξ 0‖:=(planeRotation θ).norm_map _
      have hmem:rotatedCenter θ ξ∈singleShell S.u S.v:=mem_singleShell.mpr (hn ▸ mem_singleShell.mp hx)
      exact (S.zeros hp κ hmem).mpr (hn.trans hnorm)
    have hzero:=hchain.unique (show HasDerivAt (V∘fun θ=>rotatedCenter θ ξ) 0 0 from
      by change HasDerivAt (fun θ=>V (rotatedCenter θ ξ)) _ _;rw [hfun];exact hasDerivAt_const _ _)
    rwa [rotatedCenter_zero] at hzero
  · obtain ⟨θ,hθ⟩:=rotation_of_axis ξ
    rw [hnorm] at hθ
    intro hL
    have hd:=S.radial_derivative hp κ θ
    change fderiv ℝ V (rotatedCenter θ (polygon s)) _=deriv (axisValue V) s • _ at hd
    rw [hθ,hL,zero_apply] at hd
    have hn:0<deriv (axisValue V) s:=S.slope.trans_le (S.simple p hp κ).2.1
    have hd₁:rotatedCenter θ polygonDirection≠0:=by
      intro he
      have hh:=congrArg (fun v:X=>‖v 0‖) he
      change ‖planeRotation θ (polygonDirection (0:Fin 1))‖=‖(0:E)‖ at hh
      simp only [(planeRotation θ).norm_map,direction_norm,norm_zero] at hh
      norm_num at hh
    exact (smul_ne_zero hn.ne' hd₁) hd.symm

end PlanarArxiv.AnnularGreen
