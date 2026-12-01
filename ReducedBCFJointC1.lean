import MatchingJointFromPartials
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace RadialPower.ReducedC1

variable {X E Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ E] in
/-- Evaluation of a continuously varying parameter derivative is continuous
in operator norm when its parameter domain is finite dimensional. -/
theorem bcf_parameter_derivative_evaluation_continuousOn
    {U : Set X} {Ω K : Set E} (hΩK : Ω ⊆ K)
    (D : X → X →L[ℝ] (K →ᵇ Y)) (hD : ContinuousOn D U)
    (A : X × E → X →L[ℝ] Y)
    (hA : ∀ t ∈ U, ∀ x, ∀ hx : x ∈ Ω,
      A (t,x) = (BoundedContinuousFunction.evalCLM ℝ ⟨x,hΩK hx⟩).comp (D t)) :
    ContinuousOn A (U ×ˢ Ω) := by
  rw [continuousOn_clm_apply]
  intro v
  rw [continuousOn_iff_continuous_domRestrict]
  have ht : Continuous (fun z : U ×ˢ Ω => (z : X × E).1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun z : U ×ˢ Ω => (⟨(z : X × E).2,
      hΩK z.property.2⟩ : K)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hDv : Continuous (fun z : U ×ˢ Ω => D (z : X × E).1 v) :=
    (hD.comp_continuous ht (fun z => z.property.1)).clm_apply continuous_const
  have he := hDv.eval hx
  exact he.congr (fun z => by
    change (D (z : X × E).1 v) ⟨(z : X × E).2,hΩK z.property.2⟩ =
      A ((z : X × E).1,(z : X × E).2) v
    rw [hA _ z.property.1 _ z.property.2]
    rfl)

/-- A supremum-norm C1 family and its genuine continuous spatial partial
derivative give joint C1 regularity of the original representative. -/
theorem bcf_family_joint_contDiffOn_one
    {U : Set X} {Ω K : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (F : X → K →ᵇ Y) (hF : ContDiffOn ℝ 1 F U)
    (f : X × E → Y)
    (hf : ∀ t ∈ U, ∀ x, ∀ hx : x ∈ Ω, f (t,x) = F t ⟨x,hΩK hx⟩)
    (B : X × E → E →L[ℝ] Y)
    (hB : ContinuousOn B (U ×ˢ Ω))
    (hspace : ∀ z ∈ U ×ˢ Ω, HasFDerivAt (fun x => f (z.1,x)) (B z) z.2) :
    ContDiffOn ℝ 1 f (U ×ˢ Ω) := by
  classical
  let A : X × E → X →L[ℝ] Y := fun z =>
    if hx : z.2 ∈ Ω then
      (BoundedContinuousFunction.evalCLM ℝ ⟨z.2,hΩK hx⟩).comp (fderiv ℝ F z.1)
    else 0
  have hA : ∀ t ∈ U, ∀ x, ∀ hx : x ∈ Ω,
      A (t,x) = (BoundedContinuousFunction.evalCLM ℝ ⟨x,hΩK hx⟩).comp
        (fderiv ℝ F t) := by
    intro t _ x hx
    simp only [A,dif_pos hx]
  have ha : ∀ z ∈ U ×ˢ Ω, HasFDerivAt (fun t => f (t,z.2)) (A z) z.1 := by
    intro z hz
    rw [hA z.1 hz.1 z.2 hz.2]
    have hdF : HasFDerivAt F (fderiv ℝ F z.1) z.1 :=
      (((hF z.1 hz.1).contDiffAt (hU.mem_nhds hz.1)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hd := (BoundedContinuousFunction.evalCLM ℝ (⟨z.2,hΩK hz.2⟩ : K) :
      (K →ᵇ Y) →L[ℝ] Y).hasFDerivAt.comp z.1 hdF
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz.1] with t ht
    exact hf t ht z.2 hz.2
  exact (MatchingGreen.joint_C1_of_continuous_partials hU hΩ ha hspace
    (bcf_parameter_derivative_evaluation_continuousOn hΩK (fderiv ℝ F)
      (hF.continuousOn_fderiv_of_isOpen hU (by norm_num)) A hA) hB).1

/-- The same joint-regularity result for the continuous-map model of a
compact closed spatial domain. -/
theorem continuousMap_family_joint_contDiffOn_one
    {U : Set X} {Ω K : Set E} [CompactSpace K]
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (F : X → C(K,Y)) (hF : ContDiffOn ℝ 1 F U)
    (f : X × E → Y)
    (hf : ∀ t ∈ U, ∀ x, ∀ hx : x ∈ Ω, f (t,x) = F t ⟨x,hΩK hx⟩)
    (B : X × E → E →L[ℝ] Y)
    (hB : ContinuousOn B (U ×ˢ Ω))
    (hspace : ∀ z ∈ U ×ˢ Ω, HasFDerivAt (fun x => f (z.1,x)) (B z) z.2) :
    ContDiffOn ℝ 1 f (U ×ˢ Ω) := by
  let L := (ContinuousMap.linearIsometryBoundedOfCompact K Y ℝ).toContinuousLinearEquiv
  apply bcf_family_joint_contDiffOn_one hU hΩ hΩK (fun t => L (F t))
    (L.contDiff.comp_contDiffOn hF) f
  · exact hf
  · exact hB
  · exact hspace

end RadialPower.ReducedC1
