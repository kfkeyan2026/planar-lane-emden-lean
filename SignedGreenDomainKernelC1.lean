import SignedGreenRegularIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Differentiation of an actual compact-kernel integral on the original
closure, including its curved boundary charts. -/
theorem original_kernel_integral_hasFDerivWithinAt {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (F : E → E → ℝ) (D : E → E → E →L[ℝ] ℝ)
    (hF : Continuous (fun z : closure Ω × closure Ω=>F z.1 z.2))
    (hD : Continuous (fun z : closure Ω × closure Ω=>D z.1 z.2))
    (hd : ∀x∈closure Ω,∀y∈closure Ω,HasFDerivWithinAt (fun z=>F z y) (D x y) (closure Ω) x)
    {f : E → ℝ} (hf : IntegrableOn f Ω) {x : E} (hx : x∈closure Ω) :
    HasFDerivWithinAt (fun z=>∫y in Ω,F z y*f y)
      (∫y in Ω,f y • D x y) (closure Ω) x := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨T,S,hT,hTi,hSc,hS,_hu,hpoint,hsub,hnhds⟩ :=
    closed_domain_compact_convex_chart hΩ hgraph hx isOpen_univ (mem_univ x)
  have hTS : T '' S ⊆ closure Ω := fun _ h=>(hsub h).1
  have hc : Continuous (fun z : (T '' S) × closure Ω=>
      ((⟨z.1,hTS z.1.property⟩ : closure Ω),z.2)) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd
  have hh := chart_kernel_hasFDerivWithinAt hSc hS T hT (hTi.differentiable one_ne_zero)
    (closedDomainMeasure Ω) ((closedDomain_integrable_iff Ω f).mpr hf)
    (fun z (y : closure Ω)=>F z y) (fun z (y : closure Ω)=>D z y)
    (hF.comp hc) (hD.comp hc)
    (fun z hz y=>(hd z (hTS hz) y y.property).mono hTS) hpoint
  have he : (fun z=>∫y : closure Ω,F z y*f y ∂closedDomainMeasure Ω)=
      (fun z=>∫y in Ω,F z y*f y) :=
    funext fun z=>closedDomain_integral Ω (fun y=>F z y*f y)
  rw [he,closedDomain_operator_integral Ω (fun y=>f y • D x y)] at hh
  exact hh.mono_of_mem_nhdsWithin hnhds

theorem original_kernel_integral_contDiffOn {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (F : E → E → ℝ) (D : E → E → E →L[ℝ] ℝ)
    (hF : Continuous (fun z : closure Ω × closure Ω=>F z.1 z.2))
    (hD : Continuous (fun z : closure Ω × closure Ω=>D z.1 z.2))
    (hd : ∀x∈closure Ω,∀y∈closure Ω,HasFDerivWithinAt (fun z=>F z y) (D x y) (closure Ω) x)
    {f : E → ℝ} (hf : IntegrableOn f Ω) :
    ContDiffOn ℝ 1 (fun z=>∫y in Ω,F z y*f y) (closure Ω) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hc := compact_vector_kernel_integral_continuous (closedDomainMeasure Ω)
    ((closedDomain_integrable_iff Ω f).mpr hf) _ hD
  have he : (fun x : closure Ω=>∫y : closure Ω,f y • D x y ∂closedDomainMeasure Ω)=
      (fun x : closure Ω=>∫y in Ω,f y • D x y) :=
    funext fun x=>closedDomain_operator_integral Ω (fun y=>f y • D x y)
  rw [he] at hc
  rw [show (1 : WithTop ℕ∞)=(0 : WithTop ℕ∞)+1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (finite_C4_uniqueDiffOn_closure hΩ hb hgraph)]
  refine ⟨by simp,(fun x=>∫y in Ω,f y • D x y),?_,?_⟩
  · exact contDiffOn_zero.mpr (continuousOn_iff_continuous_domRestrict.mpr hc)
  · intro x hx
    exact original_kernel_integral_hasFDerivWithinAt hΩ hb hgraph F D hF hD hd hf hx

end RadialPower.SignedGreen
