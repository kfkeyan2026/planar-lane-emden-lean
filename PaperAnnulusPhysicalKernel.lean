import PaperAnnulusPhysicalOrbit
import PaperAnnulusShellKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.Nondegenerate
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E

private theorem kernel_generator_image {U Y:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {V:Submodule ℝ U} {W:Submodule ℝ Y}
    (e:V≃L[ℝ]W) (a:V) (ha:(a:U)≠0) (hV:V=Submodule.span ℝ {(a:U)}):
    ((e a:Y)≠0) ∧ W=Submodule.span ℝ {(e a:Y)}:=by
  have anon:a≠0:=by intro he;exact ha (congrArg Subtype.val he)
  refine ⟨fun he=>anon (e.map_eq_zero_iff.mp (Subtype.ext he)),le_antisymm ?_ ?_⟩
  · intro y hy
    let b:=e.symm ⟨y,hy⟩
    have hb:(b:U)∈Submodule.span ℝ {(a:U)}:=hV ▸ b.property
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hb
    have hbc:c • a=b:=Subtype.ext hc
    have hh:=congrArg e hbc
    rw [map_smul] at hh
    change c • e a=e (e.symm ⟨y,hy⟩) at hh
    rw [e.apply_symm_apply] at hh
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hh⟩
  · exact Submodule.span_le.mpr (by simp)

def RotationKernel {r b:ℝ} {hr:0<r} {hrb:r<b} {p q:ℝ}
    (Z:Solution (annulusDomain r b hr hrb) p q):Prop:=
  let Ω:=annulus r b
  let Y:=(closure Ω→ᵇℝ)×(closure Ω→ᵇℝ)
  ∃w:Y,w≠0 ∧ HasDerivAt (fun θ=>boundedFields (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z (-θ))) w 0 ∧
    (∀v:Y,ClassicalPhysicalKernel Ω p q Z.u Z.v (closedDatumExtension v.1) (closedDatumExtension v.2) ↔
      v∈Submodule.span ℝ {w}) ∧
    ∀f g:E→ℝ,IsH01Poisson Ω (fun x=>p*(Z.v x)^(p-1)*g x) f→
      IsH01Poisson Ω (fun x=>q*(Z.u x)^(q-1)*f x) g→
      ∃v∈Submodule.span ℝ {w},closedDatumExtension v.1=ᵐ[volume.restrict Ω]f ∧
        closedDatumExtension v.2=ᵐ[volume.restrict Ω]g

/-- The entire physical linearized Dirichlet kernel of each constructed
one-peak orbit member is the derivative under actual rotations. -/
theorem ShellBranch.rotation_kernel {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}
    (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} {hp:S.threshold ≤ p} {κ:Icc k₀ k₁} {ξ:X}
    (hx:ξ∈singleShell S.u S.v) (hz:(S.family.A p (S.large.trans hp)).ambientForce κ ξ=0)
    {Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)} (hZ:S.Realizes hp κ ξ Z):RotationKernel Z:=by
  let D:=annulusDomain r b hr hrb
  let :CompactSpace (closure (annulusDomain r b hr hrb).region):=isCompact_iff_compactSpace.mp D.compact
  let A:=S.family.A p (S.large.trans hp)
  let B:=S.family.B p (S.large.trans hp)
  let x:S.family.neighborhood:=⟨ξ,interior_subset (S.family.inside hx)⟩
  let t:=(κ,x)
  let U:E→ℝ:=fun y=>(A.d t).sumU y+(A.a t).φ y
  let V:E→ℝ:=fun y=>(A.d t).sumV y+(A.a t).ψ y
  let Y:=(closure D.region→ᵇℝ)×(closure D.region→ᵇℝ)
  let M:Y→L[ℝ]Y:=ContinuousLinearMap.id ℝ Y -
    bcfDirichletCompactPart (A.d t).p ((A.d t).κ*(A.d t).p) (A.d t).hp (A.d t).hq S.family.green (B.T κ ξ).1
  let L:=fderiv ℝ (A.ambientForce κ) ξ
  have H:=S.family.kernel p (S.large.trans hp) κ x hx
  obtain ⟨e,he⟩:=H.1 hz
  have Hphys:PhysicalKernelDescription p ((κ:ℝ)*p) U V M:=(H.2 hz).2.2.1
  have hline:LinearMap.ker L.toLinearMap=Submodule.span ℝ {rotationTangent ξ}:=(S.reduced_kernel hp κ hx hz).1
  have hnon:=rotationTangent_ne ((hr.trans S.radii.1).trans_le (mem_singleShell.mp hx).1)
  let a:LinearMap.ker L.toLinearMap:=⟨rotationTangent ξ,hline ▸ Submodule.subset_span (mem_singleton _)⟩
  let w:Y:=(e a:Y)
  have hgen:=kernel_generator_image e a hnon hline
  have hw:LinearMap.ker M.toLinearMap=Submodule.span ℝ {w}:=hgen.2
  have hU:EqOn Z.u U (closure D.region):=hZ.1.trans ((A.hfields κ x).1)
  have hV:EqOn Z.v V (closure D.region):=hZ.2.trans ((A.hfields κ x).2)
  have hclass (v:Y):ClassicalPhysicalKernel D.region p ((κ:ℝ)*p) Z.u Z.v (closedDatumExtension v.1) (closedDatumExtension v.2) ↔
      ClassicalPhysicalKernel D.region p ((κ:ℝ)*p) U V (closedDatumExtension v.1) (closedDatumExtension v.2):=by
    constructor <;> rintro ⟨hf,hg,hf₀,hg₀,h⟩ <;> refine ⟨hf,hg,hf₀,hg₀,fun y hy=>?_⟩
    · simpa only [←hU (subset_closure hy),←hV (subset_closure hy)] using h y hy
    · simpa only [hU (subset_closure hy),hV (subset_closure hy)] using h y hy
  refine ⟨w,hgen.1,?_,?_,?_⟩
  · have hd:=ShellBranch.Realizes.orbit_derivative S hx hZ
    have ha:w=(fderiv ℝ (B.T κ) ξ (rotationTangent ξ)).1:=he a
    rwa [ha]
  · intro v
    rw [←hw]
    exact (hclass v).trans (Hphys.1 v).symm
  · intro f g hf hg
    have hf':IsH01Poisson D.region (fun y=>p*(V y)^(p-1)*g y) f:=isH01Poisson_source_congr D.isOpen hf
      (fun y hy=>by rw [hV (subset_closure hy)])
    have hg':IsH01Poisson D.region (fun y=>((κ:ℝ)*p)*(U y)^((κ:ℝ)*p-1)*f y) g:=isH01Poisson_source_congr D.isOpen hg
      (fun y hy=>by rw [hU (subset_closure hy)])
    obtain ⟨v,hv,ha,hb⟩:=Hphys.2 f g hf' hg'
    exact ⟨v,hw ▸ (show v∈LinearMap.ker M.toLinearMap from hv),ha,hb⟩

end PlanarArxiv.AnnularGreen
