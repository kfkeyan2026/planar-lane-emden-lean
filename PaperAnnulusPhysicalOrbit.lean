import PaperAnnulusShellBranch
import AnnulusNonuniquenessActualOrbit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower.ProjectedLinear (closedContinuousDatum)
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E

variable {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

def ShellBranch.Realizes (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} (hp:S.threshold ≤ p)
    (κ:Icc k₀ k₁) (ξ:X) (Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)):Prop:=
  let A:=S.family.A p (S.large.trans hp)
  EqOn Z.u (A.uf κ ξ) (closure (annulus r b)) ∧ EqOn Z.v (A.vf κ ξ) (closure (annulus r b))

theorem ShellBranch.realizes_exists (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} (hp:S.threshold ≤ p)
    (κ:Icc k₀ k₁) {ξ:X} (hx:ξ∈singleShell S.u S.v) (hn:‖ξ 0‖=(S.radius p hp κ).val):
    ∃Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p),S.Realizes hp κ ξ Z:=by
  let A:=S.family.A p (S.large.trans hp)
  let y:S.family.neighborhood:=⟨ξ,interior_subset (S.family.inside hx)⟩
  obtain ⟨_,Z,hU,hV⟩:=S.family.physical p (S.large.trans hp) κ y ((S.zeros hp κ hx).mpr hn)
  exact ⟨Z,fun x hx=>hU ▸ ((A.hfields κ y).1 (x:=x) hx).symm,
    fun x hx=>hV ▸ ((A.hfields κ y).2 (x:=x) hx).symm⟩

def boundedFields {D:Domain} {p q:ℝ} (Z:Solution D p q):
    (closure D.region→ᵇℝ)×(closure D.region→ᵇℝ):=
  let hb:=D.compact.isBounded.subset subset_closure
  (closedContinuousDatum hb Z.u Z.continuous_u,closedContinuousDatum hb Z.v Z.continuous_v)

theorem rotated_mem_shell {u v:ℝ} {ξ:X} (hx:ξ∈singleShell u v) (θ:ℝ):rotatedCenter θ ξ∈singleShell u v:=by
  have hn:‖(rotatedCenter θ ξ) 0‖=‖ξ 0‖:=(planeRotation θ).norm_map _
  exact mem_singleShell.mpr (hn ▸ mem_singleShell.mp hx)

theorem ShellBranch.Realizes.rotated (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} {hp:S.threshold ≤ p}
    {κ:Icc k₀ k₁} {ξ:X} (hx:ξ∈singleShell S.u S.v)
    {Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)} (hZ:S.Realizes hp κ ξ Z) (θ:ℝ):
    S.Realizes hp κ (rotatedCenter θ ξ) (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z (-θ)):=by
  let x:S.family.neighborhood:=⟨ξ,interior_subset (S.family.inside hx)⟩
  let y:S.family.neighborhood:=⟨rotatedCenter θ ξ,interior_subset (S.family.inside (rotated_mem_shell hx θ))⟩
  let A:=S.family.A p (S.large.trans hp)
  have he:=S.family.equivariant p (S.large.trans hp) κ x y (planeRotation θ) (Equiv.refl _)
    (annulus_rotation r b θ) (fun _=>rfl)
  have hpre (a:E) (ha:a∈closure (annulus r b)):planeRotation (-θ) a∈closure (annulus r b):=
    symmetry_closure_maps (D:=annulusDomain r b hr hrb) (planeRotation (-θ)) (annulus_rotation r b (-θ)) ha
  have hback (a:E):planeRotation θ (planeRotation (-θ) a)=a:=by rw [←planeRotation_add,add_neg_cancel,planeRotation_zero]
  constructor
  · intro a ha
    have hh:=he.1 (hpre a ha)
    change A.uf κ y (planeRotation θ (planeRotation (-θ) a))=A.uf κ x (planeRotation (-θ) a) at hh
    rw [hback] at hh
    exact (hZ.1 (hpre a ha)).trans hh.symm
  · intro a ha
    have hh:=he.2.1 (hpre a ha)
    change A.vf κ y (planeRotation θ (planeRotation (-θ) a))=A.vf κ x (planeRotation (-θ) a) at hh
    rw [hback] at hh
    exact (hZ.2 (hpre a ha)).trans hh.symm

theorem ShellBranch.Realizes.total (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} {hp:S.threshold ≤ p}
    {κ:Icc k₀ k₁} {ξ:X} (hx:ξ∈singleShell S.u S.v)
    {Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)} (hZ:S.Realizes hp κ ξ Z):
    ((S.family.B p (S.large.trans hp)).T κ ξ).1=boundedFields Z:=by
  let x:S.family.neighborhood:=⟨ξ,interior_subset (S.family.inside hx)⟩
  let A:=S.family.A p (S.large.trans hp)
  let B:=S.family.B p (S.large.trans hp)
  have hf:=B.total_eq κ x
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro y
    exact (hf.1 y).1.trans (((A.hfields κ x).1 y.property).symm.trans (hZ.1 y.property).symm)
  · apply BoundedContinuousFunction.ext
    intro y
    exact (hf.1 y).2.trans (((A.hfields κ x).2 y.property).symm.trans (hZ.2 y.property).symm)

theorem ShellBranch.Realizes.orbit_derivative (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} {hp:S.threshold ≤ p}
    {κ:Icc k₀ k₁} {ξ:X} (hx:ξ∈singleShell S.u S.v)
    {Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)} (hZ:S.Realizes hp κ ξ Z):
    let B:=S.family.B p (S.large.trans hp)
    HasDerivAt (fun θ=>boundedFields (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z (-θ)))
      (fderiv ℝ (B.T κ) ξ (rotationTangent ξ)).1 0:=by
  intro B
  have hi:=S.family.inside hx
  have hB:=((B.total_C1 κ ξ hi).contDiffAt (isOpen_interior.mem_nhds hi)).differentiableAt (by norm_num)
  have hd:DifferentiableAt ℝ (B.T κ) (rotatedCenter 0 ξ):=by rwa [rotatedCenter_zero]
  let Y:=(closure (annulus r b)→ᵇℝ)×(closure (annulus r b)→ᵇℝ)
  have hcurve:=(ContinuousLinearMap.fst ℝ Y (Fin 1×Fin 2→ℝ)).hasFDerivAt.comp_hasDerivAt 0
    (hd.hasFDerivAt.comp_hasDerivAt 0 (rotatedCenter_hasDerivAt ξ))
  rw [rotatedCenter_zero] at hcurve
  apply hcurve.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro θ
  exact (ShellBranch.Realizes.total S (rotated_mem_shell hx θ) (ShellBranch.Realizes.rotated S hx hZ θ)).symm

end PlanarArxiv.AnnularGreen
