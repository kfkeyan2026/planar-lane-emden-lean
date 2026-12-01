import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Cutting off the pole variable extends a jointly continuous closed/open
kernel to the closed product. No separation from the diagonal is needed. -/
theorem continuous_interior_cutoff_kernel
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω K : Set Plane} (hΩ : IsOpen Ω) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ Ω)
    (F : Plane × Plane → H) (hF : ContinuousOn F (closure Ω ×ˢ Ω)) :
    Continuous (fun z : K × closure Ω => χ z.2 • F (z.1,z.2)) := by
  let U : Set (K × closure Ω) := {z | (z.2 : Plane) ∈ Ω}
  have hy : Continuous (fun z : K × closure Ω => (z.2 : Plane)) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun z : K × closure Ω => (z.1 : Plane)) :=
    continuous_subtype_val.comp continuous_fst
  have hU : IsOpen U := hΩ.preimage hy
  have hFU : ContinuousOn (fun z : K × closure Ω => F (z.1,z.2)) U :=
    hF.comp (hx.prodMk hy).continuousOn (fun z hz => ⟨hK z.1.property,hz⟩)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : (z.2 : Plane) ∈ tsupport χ
  · exact (hχ.comp hy).continuousAt.smul ((hFU z (hs hz)).continuousAt (hU.mem_nhds (hs hz)))
  · have he : (fun w : K × closure Ω => χ w.2 • F (w.1,w.2)) =ᶠ[𝓝 z] (fun _ => (0 : H)) := by
      filter_upwards [hy.continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw,zero_smul]
    exact continuousAt_const.congr_of_eventuallyEq he

/-- Actual L1 weighting preserves continuity of a compact vector-kernel
family. Its integrable dominating function is constructed from the compact
uniform norm; the Bochner target is explicitly complete. -/
theorem compact_vector_kernel_integral_continuous
    {X K H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    (μ : Measure X) {f : X → ℝ} (hf : Integrable f μ)
    (k : K × X → H) (hk : Continuous k) :
    Continuous (fun x : K => ∫ y, f y • k (x,y) ∂μ) := by
  let ψ : C(K × X,H) := ⟨k,hk⟩
  apply continuous_of_dominated (bound := fun y => |f y| * ‖ψ‖)
  · intro x
    exact hf.aestronglyMeasurable.smul
      (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun y => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ψ (x,y)) (abs_nonneg _)
  · exact hf.norm.mul_const ‖ψ‖
  · exact Eventually.of_forall fun y =>
      (hk.comp (continuous_id.prodMk continuous_const)).const_smul (f y)

end RadialPower.SignedGreen
