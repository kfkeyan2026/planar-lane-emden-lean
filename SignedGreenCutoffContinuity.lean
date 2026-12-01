import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.SignedGreen

open Set Filter Metric
open scoped Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem continuous_cutoff_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω)
    (hsep : Disjoint K (tsupport χ))
    (kernel : Plane × Plane → F)
    (hkernel : ContinuousOn kernel
      {z | z.1 ∈ closure Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2}) :
    Continuous (fun z : K × closure Ω =>
      χ (z.2 : Plane) • kernel ((z.1 : Plane), (z.2 : Plane))) := by
  let x : K × closure Ω → Plane := fun z => z.1
  let y : K × closure Ω → Plane := fun z => z.2
  have hx : Continuous x := continuous_subtype_val.comp continuous_fst
  have hy : Continuous y := continuous_subtype_val.comp continuous_snd
  let U : Set (K × closure Ω) := {z | y z ∈ Ω ∧ x z ≠ y z}
  have hU : IsOpen U :=
    (hΩ.preimage hy).inter (isClosed_eq hx hy).isOpen_compl
  have hkU : ContinuousOn (fun z : K × closure Ω => kernel (x z, y z)) U := by
    apply hkernel.comp (hx.prodMk hy).continuousOn
    intro z hz
    exact ⟨hK z.1.property, hz.1, hz.2⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : y z ∈ tsupport χ
  · have hzU : z ∈ U := by
      refine ⟨hχΩ hz, ?_⟩
      intro hxy
      have hxS : x z ∈ tsupport χ := hxy.symm ▸ hz
      exact Set.disjoint_left.mp hsep z.1.property hxS
    have hk : ContinuousAt
        (fun w : K × closure Ω => kernel (x w, y w)) z :=
      (hkU z hzU).continuousAt (hU.mem_nhds hzU)
    exact (hχ.comp hy).continuousAt.smul hk
  · have hzero : ∀ p : Plane, p ∉ tsupport χ → χ p = 0 := by
      intro p hp
      by_contra hp0
      apply hp
      exact subset_closure (show p ∈ Function.support χ from hp0)
    have hnear : ∀ᶠ w in 𝓝 z, y w ∉ tsupport χ :=
      ((isClosed_tsupport χ).isOpen_compl.preimage hy).mem_nhds hz
    have heq :
        (fun w : K × closure Ω =>
          χ (y w) • kernel (x w, y w)) =ᶠ[𝓝 z]
        (fun _ : K × closure Ω => (0 : F)) := by
      filter_upwards [hnear] with w hw
      simp [hzero (y w) hw]
    have hzval : χ (y z) • kernel (x z, y z) = 0 := by
      simp [hzero (y z) hz]
    change Tendsto
      (fun w : K × closure Ω => χ (y w) • kernel (x w, y w))
      (𝓝 z) (𝓝 (χ (y z) • kernel (x z, y z)))
    rw [hzval]
    exact tendsto_const_nhds.congr' heq.symm

end RadialPower.SignedGreen
