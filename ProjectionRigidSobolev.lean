import ProjectionRigidWeakGradient
import ProjectionGraphL2Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual Sobolev pullback under arbitrary orthogonal affine coordinates. -/
def pullbackWitness (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} {u : V → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.MemW1pWitness 2 (u ∘ chart e a) ((chart e a) ⁻¹' Ω) where
  memLp := w.memLp.comp_measurePreserving (chart_restrict_measurePreserving e a Ω)
  weakGrad := fun x => e.symm (w.weakGrad (chart e a x))
  weakGrad_component_memLp i := by
    have hg := (w.weakGrad_memLp.comp_measurePreserving
      (chart_restrict_measurePreserving e a Ω)).continuousLinearMap_comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact hg.continuousLinearMap_comp (EuclideanSpace.proj i : V →L[ℝ] ℝ)
  isWeakGrad := weakGrad_comp_chart e a w.isWeakGrad
    (locallyIntegrableOn_of_locallyIntegrable_restrict (w.memLp.locallyIntegrable (by norm_num)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict (w.weakGrad_memLp.locallyIntegrable (by norm_num)))

@[simp] theorem pullbackWitness_gradient (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} {u : V → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) (x : V) :
    (pullbackWitness e a w).weakGrad x = e.symm (w.weakGrad (chart e a x)) := rfl

theorem rotated_component_eq (e : V ≃ₗᵢ[ℝ] V) (z : V) (i : Fin 2) :
    e.symm z i = e.symm (EuclideanSpace.single 0 1) i*z 0 +
      e.symm (EuclideanSpace.single 1 1) i*z 1 := by
  have he : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- The genuine H01 approximation predicate is preserved by arbitrary
translations and orthogonal rotations/reflections. -/
theorem memH01_comp_chart (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ} (hu : DeGiorgi.MemH01 u Ω) :
    DeGiorgi.MemH01 (u ∘ chart e a) ((chart e a) ⁻¹' Ω) := by
  obtain ⟨_,w,φ,hφ,hφc,hφs,hlim,hgrad⟩ := hu
  let F := chart e a
  let μ := volume.restrict (F ⁻¹' Ω)
  let wt := pullbackWitness e a w
  have hm := chart_restrict_measurePreserving e a Ω
  let htest (n : ℕ) : DeGiorgi.IsSmoothTestOn Ω (φ n) := ⟨hφ n,hφc n,hφs n⟩
  let ws (n : ℕ) := DeGiorgi.smoothTestWitness hΩ (htest n)
  have hdiffmem (n : ℕ) (j : Fin 2) : MemLp
      (fun x => fderiv ℝ (φ n) (F x) (EuclideanSpace.single j 1)-w.weakGrad (F x) j) 2 μ :=
    ((ws n).weakGrad_component_memLp j |>.sub (w.weakGrad_component_memLp j)).comp_measurePreserving hm
  have hdiff (j : Fin 2) : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (φ n) (F x) (EuclideanSpace.single j 1)-w.weakGrad (F x) j) 2 μ)
      atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm
        (fun x => fderiv ℝ (φ n) (F x) (EuclideanSpace.single j 1)-w.weakGrad (F x) j) 2 μ =
        eLpNorm (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single j 1)-w.weakGrad x j)
          2 (volume.restrict Ω) := by
      have ha : AEStronglyMeasurable
          (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single j 1)-w.weakGrad x j)
          (volume.restrict Ω) :=
        (((ws n).weakGrad_component_memLp j).sub (w.weakGrad_component_memLp j)).aestronglyMeasurable
      exact eLpNorm_comp_measurePreserving (p := 2) (f := F)
        (g := fun x => fderiv ℝ (φ n) x (EuclideanSpace.single j 1)-w.weakGrad x j) ha hm
    exact (hgrad j).congr' (Eventually.of_forall fun n => (he n).symm)
  refine ⟨wt.memW1p,wt,(fun n => φ n ∘ F),?_,?_,?_,?_,?_⟩
  · intro n
    exact (hφ n).comp (chart_contDiff e a)
  · intro n
    exact (hφc n).comp_homeomorph F
  · intro n
    exact (tsupport_comp_subset_preimage (φ n) F.continuous).trans (preimage_mono (hφs n))
  · have he (n : ℕ) : eLpNorm (fun x => φ n (F x)-u (F x)) 2 μ =
        eLpNorm (fun x => φ n x-u x) 2 (volume.restrict Ω) :=
      eLpNorm_comp_measurePreserving (p := 2) (f := F) (g := fun x => φ n x-u x)
        ((ws n).memLp.sub w.memLp).aestronglyMeasurable hm
    exact hlim.congr' (Eventually.of_forall fun n => (he n).symm)
  · intro i
    let c0 := e.symm (EuclideanSpace.single 0 1) i
    let c1 := e.symm (EuclideanSpace.single 1 1) i
    let D (n : ℕ) (j : Fin 2) (x : V) :=
      fderiv ℝ (φ n) (F x) (EuclideanSpace.single j 1)-w.weakGrad (F x) j
    have he (n : ℕ) (x : V) :
        fderiv ℝ (φ n ∘ F) x (EuclideanSpace.single i 1)-wt.weakGrad x i =
          c0*D n 0 x+c1*D n 1 x := by
      change DeGiorgi.smoothGradField (φ n ∘ F) x i-e.symm (w.weakGrad (F x)) i = _
      rw [smoothGradField_comp_chart e a ((hφ n).differentiable (by simp) (F x))]
      rw [← PiLp.sub_apply, ← map_sub, rotated_component_eq]
      rfl
    simp_rw [he]
    apply eLpNorm_add_tendsto_zero
      (fun n => (hdiffmem n 0).aestronglyMeasurable.const_mul c0)
      (fun n => (hdiffmem n 1).aestronglyMeasurable.const_mul c1)
    · exact bounded_multiplier_eLpNorm_tendsto (Eventually.of_forall fun _ => le_rfl) (hdiff 0)
    · exact bounded_multiplier_eLpNorm_tendsto (Eventually.of_forall fun _ => le_rfl) (hdiff 1)

end RadialPower.ProjectionBoundaryGeometry.Rigid
