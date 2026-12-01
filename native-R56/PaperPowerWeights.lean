import PaperPhysicalSchur
import Mathlib

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology
namespace PlanarArxiv.PhysicalSchur

/-- Closure-continuous functions on a bounded domain have bounded global
continuous representatives with exactly the same values on the domain. -/
theorem bounded_continuous_extension {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    {f : Plane → ℝ} (hf : ContinuousOn f (closure Ω)) :
    ∃ g : Plane → ℝ, Continuous g ∧ EqOn g f (closure Ω) ∧ ∃ M : ℝ, ∀ x, |g x| ≤ M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let fc : C(closure Ω,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩
  let fb := ContinuousMap.equivBoundedOfCompact (closure Ω) ℝ fc
  obtain ⟨g,_,hg⟩ := fb.exists_extension_norm_eq_of_isClosedEmbedding
    isClosed_closure.isClosedEmbedding_subtypeVal
  refine ⟨g,g.continuous,?_,‖g‖,?_⟩
  · intro x hx
    exact congrFun hg ⟨x,hx⟩
  · intro x
    exact g.norm_coe_le_norm x

/-- The linearized Lane–Emden weight at any exponent p≥1 has a genuine
bounded continuous multiplier representative, using only the original
closure continuity of its solution component. -/
theorem power_weight_representative {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    {w : Plane → ℝ} (hw : ContinuousOn w (closure Ω))
    (hpos : ∀ x ∈ Ω, 0 < w x) {p : ℝ} (hp : 1 ≤ p) :
    ∃ a : Plane → ℝ, Continuous a ∧
      (∀ x ∈ Ω, a x=p*(w x)^(p-1)) ∧
      (∀ x ∈ Ω, 0 ≤ a x) ∧ ∃ M : ℝ, ∀ x, |a x| ≤ M := by
  have hwc : ContinuousOn (fun x => p*(w x)^(p-1)) (closure Ω) :=
    continuousOn_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ p-1)).comp_continuousOn hw)
  obtain ⟨a,ha,he,M,hM⟩ := bounded_continuous_extension hb hwc
  refine ⟨a,ha,fun x hx => he (subset_closure hx),?_,M,hM⟩
  intro x hx
  rw [he (subset_closure hx)]
  exact mul_nonneg (by linarith) (Real.rpow_pos_of_pos (hpos x hx) _).le

end PlanarArxiv.PhysicalSchur
