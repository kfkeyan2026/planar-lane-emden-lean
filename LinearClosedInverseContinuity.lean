import LinearCoefficientOperatorContinuity
import LinearParameterInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The genuine bordered kernel condition, rather than invertibility of an
assumed solution map, is enough to continuously solve the full system. -/
theorem closed_bordered_inverse_continuousAt {T:Type*} [TopologicalSpace T]
    {Ω:Set Plane} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) {n:ℕ}
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:IsCompactOperator G)
    {a b:T→closure Ω →ᵇ ℝ} {q:T→Fin n→closure Ω →ᵇ ℝ} {t:T}
    (ha:ContinuousAt a t) (hb':ContinuousAt b t) (hq:∀j,ContinuousAt (fun s=>q s j) t)
    (hker:∀u v c,
      u=G (a t*v+finiteSourceOperator (q t) c)→
      v=G (b t*u+finiteSourceOperator (q t) c)→
      closedOrthogonalityOperator hΩ hb (q t) (u,v)=0→u=0 ∧ v=0 ∧ c=0) :
    let K:=fun s=>borderedCompactPart G
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (a s))
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (b s))
      (finiteSourceOperator (q s)) (closedOrthogonalityOperator hΩ hb (q s))
    ContinuousAt (fun s=>Ring.inverse (1-K s)) t ∧
      ∀y, (1-K t) (Ring.inverse (1-K t) y)=y ∧
        ∀z,(1-K t) z=y→z=Ring.inverse (1-K t) y := by
  dsimp only
  let K:=fun s=>borderedCompactPart G
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (a s))
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (b s))
    (finiteSourceOperator (q s)) (closedOrthogonalityOperator hΩ hb (q s))
  have hc:IsCompactOperator (K t) := borderedCompactPart_isCompact _ _ _ _ _ hG
  have hk:∀z,K t z=z→z=0 := by
    rintro ⟨⟨u,v⟩,c⟩ hz
    have h1:=congrArg (fun w:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin n→ℝ)=>w.1.1) hz
    have h2:=congrArg (fun w:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin n→ℝ)=>w.1.2) hz
    have h3:=congrArg (fun w:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin n→ℝ)=>w.2) hz
    change G (a t*v+finiteSourceOperator (q t) c)=u at h1
    change G (b t*u+finiteSourceOperator (q t) c)=v at h2
    change c-closedOrthogonalityOperator hΩ hb (q t) (u,v)=c at h3
    obtain ⟨hu,hv,hc'⟩:=hker u v c h1.symm h2.symm (sub_eq_self.mp h3)
    simp [hu,hv,hc']
  exact ⟨compact_resolvent_continuousAt
    (closed_bordered_family_continuousAt hΩ hb G ha hb' hq) hc hk,
    compact_resolvent_solves (K t) hc hk⟩

end RadialPower.ProjectedLinear
