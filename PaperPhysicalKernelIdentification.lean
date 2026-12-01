import PaperDirichletKernelIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge RadialPower.Nondegenerate
open RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

def ClassicalPhysicalKernel (Ω:Set E) (p q:ℝ) (U V f g:E→ℝ) : Prop :=
  ContDiffOn ℝ 2 f Ω ∧ ContDiffOn ℝ 2 g Ω ∧
  EqOn f 0 (frontier Ω) ∧ EqOn g 0 (frontier Ω) ∧
  ∀x∈Ω,-Laplacian.laplacian f x=p*(V x)^(p-1)*g x ∧
    -Laplacian.laplacian g x=q*(U x)^(q-1)*f x

def PhysicalKernelDescription {Ω:Set E} (p q:ℝ) (U V:E→ℝ)
    (L:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))→L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))) : Prop :=
  (∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),L w=0 ↔
    ClassicalPhysicalKernel Ω p q U V (closedDatumExtension w.1) (closedDatumExtension w.2)) ∧
  (∀f g:E→ℝ,IsH01Poisson Ω (fun x=>p*(V x)^(p-1)*g x) f →
    IsH01Poisson Ω (fun x=>q*(U x)^(q-1)*f x) g →
    ∃w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),L w=0 ∧
      closedDatumExtension w.1=ᵐ[volume.restrict Ω]f ∧
      closedDatumExtension w.2=ᵐ[volume.restrict Ω]g)

/-- Identification with the genuine coefficients p V^(p-1), q U^(q-1),
including every arbitrary H01 weak representative. -/
theorem physical_kernel_identification {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p q:ℝ) (hp:1 < p) (hq:1 < q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:ClosedDirichletGraph G)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (U V:E→ℝ)
    (hz:∀x:closure Ω,z.1 x=U x ∧ z.2 x=V x)
    (hUc:ContinuousOn U (closure Ω)) (hVc:ContinuousOn V (closure Ω))
    (hU1:ContDiffOn ℝ 1 U Ω) (hV1:ContDiffOn ℝ 1 V Ω)
    (hpos:∀x∈Ω,0 < U x ∧ 0 < V x) :
    PhysicalKernelDescription p q U V
      (ContinuousLinearMap.id ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) -
        bcfDirichletCompactPart p q hp hq G z) := by
  let A:=bcfPowerCoefficient p hp z.2
  let B:=bcfPowerCoefficient q hq z.1
  let a:=fun x=>p*(V x)^(p-1)
  let b:=fun x=>q*(U x)^(q-1)
  have hA:∀x (hx:x∈Ω),a x=A ⟨x,subset_closure hx⟩:=by
    intro x hx
    simp only [a,A,bcfPowerCoefficient_apply,(hz ⟨x,subset_closure hx⟩).2,
      max_eq_left (hpos x hx).2.le]
  have hB:∀x (hx:x∈Ω),b x=B ⟨x,subset_closure hx⟩:=by
    intro x hx
    simp only [b,B,bcfPowerCoefficient_apply,(hz ⟨x,subset_closure hx⟩).1,
      max_eq_left (hpos x hx).1.le]
  have ha:ContinuousOn a (closure Ω):=
    (hVc.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul p
  have hb':ContinuousOn b (closure Ω):=
    (hUc.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul q
  have ha1:ContDiffOn ℝ 1 a Ω:=
    contDiffOn_const.mul (hV1.rpow_const_of_ne (fun x hx=>(hpos x hx).2.ne'))
  have hb1:ContDiffOn ℝ 1 b Ω:=
    contDiffOn_const.mul (hU1.rpow_const_of_ne (fun x hx=>(hpos x hx).1.ne'))
  have hblock (w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
      (ContinuousLinearMap.id ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) -
        bcfDirichletCompactPart p q hp hq G z) w=0 ↔
      (w.1=G (A*w.2) ∧ w.2=G (B*w.1)) := by
    change (w.1-G (A*w.2),w.2-G (B*w.1))=(0,0) ↔ _
    simp only [Prod.mk.injEq,sub_eq_zero]
  constructor
  · intro w
    rw [hblock]
    exact bcf_coupled_kernel_iff_classical hΩ hb hg G hG A B a b hA hB ha hb' ha1 hb1 w
  · intro f g hf hgg
    obtain ⟨w,hwf,hwg,hwu,hwv⟩:=weak_coupled_kernel_has_bcf_representative
      hΩ hb hg G hG A B a b hA hB ha hb' ha1 hb1 hf hgg
    exact ⟨w,(hblock w).mpr ⟨hwu,hwv⟩,hwf,hwg⟩

end PlanarArxiv.Construction
