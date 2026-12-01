import ProjectionRigidSobolev
import ProjectionSobolevH2Norm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
open RadialPower.ProjectionBoundaryRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Restricted-volume preservation gives exact L2 transport of actual data. -/
theorem chart_l2Size_eq (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {F : Type*} [NormedAddCommGroup F] {Ω : Set V} {f : V → F}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    l2Size ((chart e a) ⁻¹' Ω) (f ∘ chart e a)=l2Size Ω f :=
  congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := 2)
    hf.aestronglyMeasurable (chart_restrict_measurePreserving e a Ω))

/-- The vector gradient norm is exactly preserved by the actual orthogonal
Sobolev pullback, including the restricted domain measure. -/
theorem pullbackWitness_gradient_l2Size_eq (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} {u : V → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    l2Size ((chart e a) ⁻¹' Ω) (pullbackWitness e a w).weakGrad=
      l2Size Ω w.weakGrad := by
  calc
    _ = l2Size ((chart e a) ⁻¹' Ω) (w.weakGrad ∘ chart e a) := by
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae
      exact Eventually.of_forall (fun x => e.symm.norm_map (w.weakGrad (chart e a x)))
    _ = _ := chart_l2Size_eq e a w.weakGrad_memLp

/-- The coordinate-sum W12 size has a universal factor two under all rigid
charts. The constant is independent of the chart, solution and domain. -/
theorem pullbackWitness_w12Size_le (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} {u : V → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    w12Size (pullbackWitness e a w) ≤ 2*w12Size w := by
  let wt := pullbackWitness e a w
  have hp (i : Fin 2) : l2Size ((chart e a) ⁻¹' Ω) (fun x => wt.weakGrad x i) ≤
      ∑ j : Fin 2,l2Size Ω (fun x => w.weakGrad x j) := by
    have hh := l2Size_le_mul (wt.weakGrad_component_memLp i) wt.weakGrad_memLp
      (C := 1) (Eventually.of_forall (fun x => by
        simpa only [one_mul] using PiLp.norm_apply_le (wt.weakGrad x) i))
    simp only [one_mul] at hh
    exact hh.trans ((pullbackWitness_gradient_l2Size_eq e a w).le.trans
      (l2Size_vector_le_components w.weakGrad_memLp))
  have hvalue := chart_l2Size_eq e a w.memLp
  have h0 := hp 0
  have h1 := hp 1
  have hn := l2Size_nonneg Ω u
  change l2Size ((chart e a) ⁻¹' Ω) (u ∘ chart e a)+
    ∑ i : Fin 2,l2Size ((chart e a) ⁻¹' Ω) (fun x => wt.weakGrad x i) ≤ _
  rw [hvalue]
  simp only [w12Size,Fin.sum_univ_two] at h0 h1 ⊢
  linarith

/-- The same bound holds for any genuine weak-gradient witness of the rigid
pullback, by actual weak-derivative uniqueness on the open domain. -/
theorem chart_w12Size_le (e : V ≃ₗᵢ[ℝ] V) (a : V) {Ω : Set V} (hΩ : IsOpen Ω)
    {u : V → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wt : DeGiorgi.MemW1pWitness 2 (u ∘ chart e a) ((chart e a) ⁻¹' Ω)) :
    w12Size wt ≤ 2*w12Size w := by
  rw [w12Size_witness_eq (hΩ.preimage (chart e a).continuous) wt (pullbackWitness e a w)]
  exact pullbackWitness_w12Size_le e a w

end RadialPower.ProjectionBoundaryGeometry.Rigid
