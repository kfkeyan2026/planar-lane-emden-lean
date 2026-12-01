import Mathlib

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.MatchingGreen

variable {E P F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem joint_C1_of_continuous_partials
    {f : E × P → F}
    {a : E × P → E →L[ℝ] F}
    {b : E × P → P →L[ℝ] F}
    {s : Set E} {t : Set P}
    (hs : IsOpen s)
    (ht : IsOpen t)
    (ha : ∀ z ∈ s ×ˢ t,
      HasFDerivAt (fun x => f (x, z.2)) (a z) z.1)
    (hb : ∀ z ∈ s ×ˢ t,
      HasFDerivAt (fun p => f (z.1, p)) (b z) z.2)
    (hca : ContinuousOn a (s ×ˢ t))
    (hcb : ContinuousOn b (s ×ˢ t)) :
    ContDiffOn ℝ 1 f (s ×ˢ t) ∧
      ∀ z ∈ s ×ˢ t, HasFDerivAt f ((a z).coprod (b z)) z := by
  have hopen : IsOpen (s ×ˢ t) := hs.prod ht
  let d : E × P → (E × P →L[ℝ] F) :=
    fun z => (a z).coprod (b z)
  have d_eq :
      d = fun z =>
        (a z).comp (ContinuousLinearMap.fst ℝ E P) +
        (b z).comp (ContinuousLinearMap.snd ℝ E P) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hd : ContinuousOn d (s ×ˢ t) := by
    intro z hz
    have hda : ContinuousAt a z :=
      hca.continuousAt (hopen.mem_nhds hz)
    have hdb : ContinuousAt b z :=
      hcb.continuousAt (hopen.mem_nhds hz)
    have hdc : ContinuousAt d z := by
      rw [d_eq]
      exact
        (hda.clm_comp continuousAt_const).add
          (hdb.clm_comp continuousAt_const)
    exact hdc.continuousWithinAt
  have hderiv :
      ∀ z ∈ s ×ˢ t, HasFDerivAt f (d z) z := by
    intro z hz
    have hna :
        ∀ᶠ v in 𝓝 z,
          HasFDerivAt (fun x => f (x, v.2)) (a v) v.1 := by
      filter_upwards [hopen.mem_nhds hz] with v hv
      exact ha v hv
    have hnb :
        ∀ᶠ v in 𝓝 z,
          HasFDerivAt (fun p => f (v.1, p)) (b v) v.2 := by
      filter_upwards [hopen.mem_nhds hz] with v hv
      exact hb v hv
    have hstrict :=
      hasStrictFDerivAt_uncurry_coprod
        (𝕜 := ℝ)
        (u := z)
        (f := fun x p => f (x, p))
        (f₁ := fun x p => a (x, p))
        (f₂ := fun x p => b (x, p))
        hna hnb
        (hca.continuousAt (hopen.mem_nhds hz))
        (hcb.continuousAt (hopen.mem_nhds hz))
    exact hstrict.hasFDerivAt
  constructor
  · intro z hz
    have hc : ContDiffAt ℝ 1 f z :=
      contDiffAt_one_iff.mpr
        ⟨d, s ×ˢ t, hopen.mem_nhds hz, hd, hderiv⟩
    exact hc.contDiffWithinAt
  · exact hderiv

end RadialPower.MatchingGreen
