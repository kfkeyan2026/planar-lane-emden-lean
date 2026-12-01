import CorrectionBCFSameBranchC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace RadialPower.TransportCorrection
open NonlinearFixedPoint

/-- A continuous selected subtype branch has an ambient representative which
is continuous at every interior point and agrees at every point of the set. -/
theorem continuous_subtype_ambient_extension
    {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] [Zero E]
    (K : Set P) (z : K → E) (hz : Continuous z) :
    ∃ Z : P → E, (∀ x : K,Z x=z x) ∧ ∀ x∈interior K,ContinuousAt Z x := by
  classical
  let Z : P → E := fun x => if h : x∈K then z ⟨x,h⟩ else 0
  have he (x : K) : Z x=z x := by simp only [Z,dif_pos x.property]
  have hZ : ContinuousOn Z K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hfun : K.domRestrict Z=z := funext he
    rw [hfun]
    exact hz
  exact ⟨Z,he,fun x hx => hZ.continuousAt (mem_interior_iff_mem_nhds.mp hx)⟩

/-- On the interior of the enlarged configuration set, the same selected
subtype branch has genuine ambient C1 regularity. No Banach-space structure
on the subtype is assumed or used. -/
theorem subtype_bcf_branch_contDiffOn
    {P X ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [TopologicalSpace X] [CompactSpace X] [Fintype ι]
    (K : Set P) (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (B : P → (X →ᵇ ℝ) × (X →ᵇ ℝ)) (Q : P → ι → X →ᵇ ℝ)
    (z : K → ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ))
    (hB : ContDiffOn ℝ 1 B (interior K)) (hQ : ContDiffOn ℝ 1 Q (interior K))
    (hz : Continuous z)
    (hzero : ∀ x : K,bcfAugmentedMap p q hp hq G I (B x) (Q x) (z x)=0)
    (hi : ∀ x : K,(bcfAugmentedDerivative p q hp hq G I (Q x) (z x).1).IsInvertible) :
    ∃ Z : P → ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ),
      (∀ x : K,Z x=z x) ∧ ContDiffOn ℝ 1 Z (interior K) := by
  obtain ⟨Z,he,hZ⟩ := continuous_subtype_ambient_extension K z hz
  refine ⟨Z,he,?_⟩
  intro x hx
  have hxK : x∈K := interior_subset hx
  have hzero' : ∀ᶠ b in 𝓝 x,bcfAugmentedMap p q hp hq G I (B b) (Q b) (Z b)=0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with b hb
    rw [he ⟨b,hb⟩]
    exact hzero ⟨b,hb⟩
  have hi' : (bcfAugmentedDerivative p q hp hq G I (Q x) (Z x).1).IsInvertible := by
    rw [he ⟨x,hxK⟩]
    exact hi ⟨x,hxK⟩
  exact (bcf_augmented_same_branch_contDiffAt p q hp hq G I B Q Z x
    ((hB x hx).contDiffAt (isOpen_interior.mem_nhds hx))
    ((hQ x hx).contDiffAt (isOpen_interior.mem_nhds hx)) (hZ x hx) hzero' hi').contDiffWithinAt

end RadialPower.TransportCorrection
