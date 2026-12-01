import LinearGraphHigherExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rigidPullbackWitness_atExponent (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} {u : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : WitnessAtExponent p w) :
    WitnessAtExponent p (Rigid.pullbackWitness e a w) := by
  have hm := Rigid.chart_restrict_measurePreserving e a Ω
  refine ⟨hw.1.comp_measurePreserving hm,?_⟩
  intro i
  have hh := (((hw.2 0).comp_measurePreserving hm).const_mul
    (e.symm (EuclideanSpace.single 0 1) i)).add
    (((hw.2 1).comp_measurePreserving hm).const_mul (e.symm (EuclideanSpace.single 1 1) i))
  convert hh using 1
  funext x
  exact Rigid.rotated_component_eq e (w.weakGrad (Rigid.chart e a x)) i

theorem rigidPullbackWitness_secondAtExponent (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} {u : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : SecondWitnessAtExponent p w) :
    SecondWitnessAtExponent p (Rigid.pullbackWitness e a w) := by
  obtain ⟨wd0,hd0⟩ := hw.2 0
  obtain ⟨wd1,hd1⟩ := hw.2 1
  let v0 := Rigid.pullbackWitness e a wd0
  let v1 := Rigid.pullbackWitness e a wd1
  have hv0 : WitnessAtExponent p v0 := rigidPullbackWitness_atExponent e a wd0 hd0
  have hv1 : WitnessAtExponent p v1 := rigidPullbackWitness_atExponent e a wd1 hd1
  refine ⟨rigidPullbackWitness_atExponent e a w hw.1,?_⟩
  intro i
  let c0 := e.symm (EuclideanSpace.single 0 1) i
  let c1 := e.symm (EuclideanSpace.single 1 1) i
  have he : (fun x => (Rigid.pullbackWitness e a w).weakGrad x i) =
      fun x => c0*w.weakGrad (Rigid.chart e a x) 0+c1*w.weakGrad (Rigid.chart e a x) 1 := by
    funext x
    exact Rigid.rotated_component_eq e (w.weakGrad (Rigid.chart e a x)) i
  rw [he]
  exact ⟨(v0.smul c0).add (v1.smul c1),
    witnessAtExponent_add _ _ (witnessAtExponent_smul v0 hv0 c0)
      (witnessAtExponent_smul v1 hv1 c1)⟩

theorem exists_rigid_inverse_secondAtExponent (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} {u : E → ℝ} {p : ℝ≥0∞}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : SecondWitnessAtExponent p w) :
    ∃ v : DeGiorgi.MemW1pWitness 2 (u ∘ (Rigid.chart e a).symm)
      ((Rigid.chart e a).symm ⁻¹' Ω), SecondWitnessAtExponent p v := by
  have he : Rigid.chart e.symm (-e.symm a) = (Rigid.chart e a).symm := by
    ext x
    simp [Rigid.chart_apply,Rigid.chart_symm_apply,sub_eq_add_neg]
  rw [← he]
  exact ⟨Rigid.pullbackWitness e.symm (-e.symm a) w,
    rigidPullbackWitness_secondAtExponent e.symm (-e.symm a) w hw⟩

/-- Both genuine weak orders and their higher integrability return through
the actual inverse oriented graph chart to the physical representative. -/
theorem exists_oriented_graph_return_secondAtExponent (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} (hΩ : IsOpen Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} {p : ℝ≥0∞} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : SecondWitnessAtExponent p w) :
    let T := ClassicalBridge.orientedGraphChart e a (hχ.of_le (by norm_num))
    ∃ v : DeGiorgi.MemW1pWitness 2 (u ∘ T.symm) (T.symm ⁻¹' Ω),
      SecondWitnessAtExponent p v := by
  let wf := graphW12Witness hΩ hχ.neg hc.neg w
  have hf := graphW12Witness_secondAtExponent hΩ hχ.neg hc.neg w hw
  have hr := exists_rigid_inverse_secondAtExponent e a wf hf
  exact hr

end RadialPower.ProjectedLinear
