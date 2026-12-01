import ProjectionCutoffWeakWitness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

def cutoffFlux (Ω : Set EuclideanPlane) (A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane)
    (u η : EuclideanPlane → ℝ) (x : EuclideanPlane) : EuclideanPlane :=
  Ω.indicator u x • A x (DeGiorgi.smoothGradField η x)

def cutoffForcing (Ω : Set EuclideanPlane) (A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane)
    (G : EuclideanPlane → EuclideanPlane) (f η : EuclideanPlane → ℝ) (x : EuclideanPlane) : ℝ :=
  η x*Ω.indicator f x - ⟪A x (Ω.indicator G x),DeGiorgi.smoothGradField η x⟫_ℝ

theorem bounded_smul_field_memLp {μ : Measure EuclideanPlane}
    {u : EuclideanPlane → ℝ} {G : EuclideanPlane → EuclideanPlane}
    (hu : MemLp u 2 μ) (hG : AEStronglyMeasurable G μ)
    {C : ℝ} (hb : ∀ x, ‖G x‖ ≤ C) : MemLp (fun x => u x • G x) 2 μ := by
  apply MemLp.of_le_mul (c := C) hu (hu.aestronglyMeasurable.smul hG)
  filter_upwards [] with x
  change ‖u x • G x‖ ≤ C*‖u x‖
  rw [norm_smul]
  calc
    ‖u x‖*‖G x‖ ≤ ‖u x‖*C := mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ = C*‖u x‖ := mul_comm _ _

theorem bounded_inner_field_memLp {μ : Measure EuclideanPlane}
    {G H : EuclideanPlane → EuclideanPlane} (hG : MemLp G 2 μ)
    (hH : AEStronglyMeasurable H μ) {C : ℝ} (hb : ∀ x, ‖H x‖ ≤ C) :
    MemLp (fun x => ⟪G x,H x⟫_ℝ) 2 μ := by
  apply MemLp.of_le_mul (c := C) hG (hG.aestronglyMeasurable.inner hH)
  filter_upwards [] with x
  exact (norm_inner_le_norm _ _).trans <| by
    calc
      ‖G x‖*‖H x‖ ≤ ‖G x‖*C := mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
      _ = C*‖G x‖ := mul_comm _ _

theorem cutoff_forcing_whole_L2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane} (hA : Continuous A)
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ x, ‖A x‖ ≤ M)
    {u f η : EuclideanPlane → ℝ} {G : EuclideanPlane → EuclideanPlane}
    (hu : MemLp u 2 (volume.restrict Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η) :
    MemLp (cutoffFlux Ω A u η) 2 volume ∧
    MemLp (cutoffForcing Ω A G f η) 2 volume ∧
    MemLp (fun x => η x • A x (Ω.indicator G x)) 2 volume ∧
    MemLp (fun x => ⟪A x (Ω.indicator G x),DeGiorgi.smoothGradField η x⟫_ℝ) 2 volume := by
  obtain ⟨C₀,C₁,C₂,_,_,_,hb,_,hdb⟩ := compact_smooth_cutoff_bounds hη hc
  have hu0 := (memLp_indicator_iff_restrict hΩ.measurableSet).2 hu
  have hf0 := (memLp_indicator_iff_restrict hΩ.measurableSet).2 hf
  have hG0 := (memLp_indicator_iff_restrict hΩ.measurableSet).2 hG
  have hAG : MemLp (fun x => A x (Ω.indicator G x)) 2 volume := by
    simpa only [Measure.restrict_univ] using
      bounded_continuous_clm_memLp isOpen_univ hA (fun x _ => hbA x)
        (by simpa only [Measure.restrict_univ] using hG0)
  have hdη := continuous_smoothGradField (hη.of_le (by norm_cast))
  have hscalar : MemLp (fun x => η x*Ω.indicator f x) 2 volume :=
    bounded_multiplier_memLp hη.continuous.aestronglyMeasurable (Eventually.of_forall hb) hf0
  have hi := bounded_inner_field_memLp hAG hdη.aestronglyMeasurable hdb
  refine ⟨?_,hscalar.sub hi,?_,hi⟩
  · apply bounded_smul_field_memLp hu0 (hA.clm_apply hdη).aestronglyMeasurable
    intro x
    exact ((A x).le_opNorm _).trans <| mul_le_mul (hbA x) (hdb x) (norm_nonneg _) hM
  · apply MemLp.of_le_mul (c := C₀) hAG (hη.continuous.aestronglyMeasurable.smul hAG.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖η x • A x (Ω.indicator G x)‖ ≤ C₀*‖A x (Ω.indicator G x)‖
    simpa only [norm_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (A x (Ω.indicator G x)))

end RadialPower.ProjectionBoundaryGeometry
