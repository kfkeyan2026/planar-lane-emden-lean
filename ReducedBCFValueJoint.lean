import ReducedBCFJointC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace RadialPower.ReducedC1

theorem bcf_value_joint_contDiffOn_one
    {X E Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} {Ω K : Set E}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (F : X → K →ᵇ Y) (hF : ContDiffOn ℝ 1 F U)
    (G : X → K →ᵇ (E →L[ℝ] Y)) (hG : ContinuousOn G U)
    (f : X → E → Y)
    (hf : ∀ t ∈ U, ∀ x : E, ∀ hx : x ∈ Ω,
      F t ⟨x, hΩK hx⟩ = f t x)
    (hspace : ∀ t ∈ U, ∀ x : E, ∀ hx : x ∈ Ω,
      HasFDerivAt (f t) (G t ⟨x, hΩK hx⟩) x) :
    ContDiffOn ℝ 1 (fun z : X × E => f z.1 z.2) (U ×ˢ Ω) := by
  have hB : ContinuousOn
      (fun z : X × E => fderiv ℝ (f z.1) z.2) (U ×ˢ Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ht : Continuous (fun z : U ×ˢ Ω => (z : X × E).1) :=
      continuous_fst.comp continuous_subtype_val
    have hx : Continuous (fun z : U ×ˢ Ω =>
        (⟨(z : X × E).2, hΩK z.property.2⟩ : K)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hGc : Continuous (fun z : U ×ˢ Ω => G (z : X × E).1) :=
      hG.comp_continuous ht (fun z => z.property.1)
    exact (hGc.eval hx).congr (fun z =>
      (hspace (z : X × E).1 z.property.1
        (z : X × E).2 z.property.2).fderiv.symm)
  apply bcf_family_joint_contDiffOn_one hU hΩ hΩK F hF
    (fun z : X × E => f z.1 z.2)
    (fun t ht x hx => (hf t ht x hx).symm)
    (fun z : X × E => fderiv ℝ (f z.1) z.2) hB
  intro z hz
  change HasFDerivAt (f z.1) (fderiv ℝ (f z.1) z.2) z.2
  rw [(hspace z.1 hz.1 z.2 hz.2).fderiv]
  exact hspace z.1 hz.1 z.2 hz.2

end RadialPower.ReducedC1
