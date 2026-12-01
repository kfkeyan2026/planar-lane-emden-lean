import ProjectionGraphCompactTests
import ProjectionWeakC1Multiplier
import ProjectionGraphL2Approximation
import ProjectionEuclideanGraphCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

local notation "E" => EuclideanSpace ℝ (Fin 2)

def w12GraphHomeomorph {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) :
    E ≃ₜ E where
  toEquiv :=
    { toFun := euclideanGraphLift χ
      invFun := euclideanGraphFlatten χ
      left_inv := (euclideanGraphLift_inverse χ).1
      right_inv := (euclideanGraphLift_inverse χ).2 }
  continuous_toFun := (euclideanGraphLift_contDiff hχ).continuous
  continuous_invFun := by
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact (euclideanGraphLift_contDiff hχ.neg).continuous

theorem graph_integral_comp {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (f : E → ℝ) :
    (∫ x in euclideanGraphLift χ ⁻¹' Ω, f (euclideanGraphLift χ x)) =
      ∫ x in Ω, f x := by
  exact (euclideanGraphLift_restrict_measurePreserving hχ hΩ.measurableSet).integral_comp
    (w12GraphHomeomorph hχ).measurableEmbedding f

theorem graph_integrable_test_mul {Ω : Set E}
    {f q : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hq : Continuous q) (hc : HasCompactSupport q) :
    Integrable (fun x => f x * q x) (volume.restrict Ω) := by
  have hl := hf.locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hi := hl.integrable_smul_right_of_hasCompactSupport hq hc
  simpa [smul_eq_mul] using hi

theorem graph_deriv_bounded {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ K : ℝ, ∀ t : ℝ, |deriv χ t| ≤ K := by
  have hd : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hdc : HasCompactSupport (deriv χ) := hc.deriv
  have hb : BddAbove ((fun t : ℝ => |deriv χ t|) '' tsupport (deriv χ)) :=
    (hdc.isCompact.image hd.continuous.abs).bddAbove
  obtain ⟨K, hK⟩ := hb
  refine ⟨max K 0, fun t => ?_⟩
  by_cases ht : t ∈ tsupport (deriv χ)
  · exact (hK ⟨t, ht, rfl⟩).trans (le_max_left K 0)
  · have hz : deriv χ t = 0 := by
      by_contra hn
      apply ht
      exact subset_tsupport _ hn
    simp only [hz, abs_zero]
    exact le_max_right K 0

noncomputable def graphW12Witness {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.MemW1pWitness 2 (u ∘ euclideanGraphLift χ)
      (euclideanGraphLift χ ⁻¹' Ω) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hdχ : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hF : ContDiff ℝ 1 (euclideanGraphLift χ) :=
    euclideanGraphLift_contDiff hχ1
  have hI : ContDiff ℝ 1 (euclideanGraphFlatten χ) := by
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact euclideanGraphLift_contDiff hχ1.neg
  have hm := euclideanGraphLift_restrict_measurePreserving hχ1 hΩ.measurableSet
  let K := (graph_deriv_bounded hχ hc).choose
  have hK : ∀ t : ℝ, |deriv χ t| ≤ K :=
    (graph_deriv_bounded hχ hc).choose_spec
  have hcoef : Continuous (fun x : E => deriv χ (x 0)) :=
    hdχ.continuous.comp (by fun_prop)
  have hcoefLp (f : E → ℝ) (hf : MemLp f 2 (volume.restrict Ω)) :
      MemLp (fun x => deriv χ (x 0) * f x) 2 (volume.restrict Ω) := by
    exact bounded_multiplier_memLp hcoef.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hK (x 0)) hf
  have hucoef := hcoefLp u w.memLp
  have hgcoef := hcoefLp (fun x => w.weakGrad x 1)
    (w.weakGrad_component_memLp 1)
  have htrans :
      DeGiorgi.HasWeakPartialDeriv (1 : Fin 2)
        (fun x => deriv χ (x 0) * w.weakGrad x 1)
        (fun x => deriv χ (x 0) * u x) Ω :=
    RadialPower.ProjectionBoundaryRegularity.weakPartial_mul_transverse_C1
      hΩ (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide)
      (w.isWeakGrad 1) hdχ w.memLp (w.weakGrad_component_memLp 1)
  refine
    { memLp := w.memLp.comp_measurePreserving hm
      weakGrad := euclideanPullbackGradient χ w.weakGrad
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · intro i
    have hg0 := (w.weakGrad_component_memLp 0).comp_measurePreserving hm
    have hg1 := (w.weakGrad_component_memLp 1).comp_measurePreserving hm
    have hcm :
        AEStronglyMeasurable (fun x : E => deriv χ (x 0))
          (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
      hcoef.aestronglyMeasurable
    have hmul := bounded_multiplier_memLp hcm
      (Filter.Eventually.of_forall fun x => hK (x 0)) hg1
    fin_cases i
    · change MemLp
        (fun x => w.weakGrad (euclideanGraphLift χ x) 0 +
          deriv χ (x 0) * w.weakGrad (euclideanGraphLift χ x) 1)
        2 (volume.restrict (euclideanGraphLift χ ⁻¹' Ω))
      simpa only [Function.comp_def, Pi.add_def] using hg0.add hmul
    · change MemLp
        (fun x => w.weakGrad (euclideanGraphLift χ x) 1)
        2 (volume.restrict (euclideanGraphLift χ ⁻¹' Ω))
      simpa only [Function.comp_def, Pi.add_apply] using hg1
  · intro i φ hφ hφc hφs
    let ψ : E → ℝ := φ ∘ euclideanGraphFlatten χ
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hψ : ContDiff ℝ 1 ψ := hφ1.comp hI
    have hψc : HasCompactSupport ψ := by
      dsimp [ψ]
      rw [euclideanGraphFlatten_eq_lift_neg]
      exact euclideanGraphLift_compact_comp hχ1.neg hφc
    have hψs : tsupport ψ ⊆ Ω := by
      intro x hx
      have hi :
          euclideanGraphFlatten χ x ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ hI.continuous hx
      have hs := hφs hi
      change euclideanGraphLift χ (euclideanGraphFlatten χ x) ∈ Ω at hs
      simpa only [(euclideanGraphLift_inverse χ).2 x] using hs
    have hψF : ψ ∘ euclideanGraphLift χ = φ := by
      funext x
      change φ (euclideanGraphFlatten χ (euclideanGraphLift χ x)) = φ x
      rw [(euclideanGraphLift_inverse χ).1 x]
    have hψval (x : E) : ψ (euclideanGraphLift χ x) = φ x :=
      congrFun hψF x
    have hchain (x : E) :
        (fderiv ℝ φ x) (EuclideanSpace.single 0 1) =
          (fderiv ℝ ψ (euclideanGraphLift χ x)) (EuclideanSpace.single 0 1) +
            deriv χ (x 0) *
              (fderiv ℝ ψ (euclideanGraphLift χ x)) (EuclideanSpace.single 1 1) ∧
        (fderiv ℝ φ x) (EuclideanSpace.single 1 1) =
          (fderiv ℝ ψ (euclideanGraphLift χ x)) (EuclideanSpace.single 1 1) := by
      have hh := euclideanGraphLift_fderiv_partials
        (hχ1.differentiable one_ne_zero (x 0))
        (hψ.differentiable one_ne_zero (euclideanGraphLift χ x))
      rwa [hψF] at hh
    let q0 : E → ℝ :=
      fun x => (fderiv ℝ ψ x) (EuclideanSpace.single 0 1)
    let q1 : E → ℝ :=
      fun x => (fderiv ℝ ψ x) (EuclideanSpace.single 1 1)
    have hq0 : Continuous q0 :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hq1 : Continuous q1 :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hq0c : HasCompactSupport q0 :=
      hψc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single 0 1)
    have hq1c : HasCompactSupport q1 :=
      hψc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single 1 1)
    have hA := graph_integrable_test_mul w.memLp hq0 hq0c
    have hB := graph_integrable_test_mul hucoef hq1 hq1c
    have hC := graph_integrable_test_mul
      (w.weakGrad_component_memLp 0) hψ.continuous hψc
    have hD := graph_integrable_test_mul hgcoef hψ.continuous hψc
    have hweak0 :
        (∫ x in Ω, u x * q0 x) =
          -(∫ x in Ω, w.weakGrad x 0 * ψ x) := by
      exact RadialPower.ProjectionBoundaryRegularity.weakPartial_integral_compactC1
        hΩ w.memLp (w.weakGrad_component_memLp 0)
        (w.isWeakGrad 0) hψ hψc hψs
    have hweak1 :
        (∫ x in Ω, u x * q1 x) =
          -(∫ x in Ω, w.weakGrad x 1 * ψ x) := by
      exact RadialPower.ProjectionBoundaryRegularity.weakPartial_integral_compactC1
        hΩ w.memLp (w.weakGrad_component_memLp 1)
        (w.isWeakGrad 1) hψ hψc hψs
    have hweakc :
        (∫ x in Ω, (deriv χ (x 0) * u x) * q1 x) =
          -(∫ x in Ω, (deriv χ (x 0) * w.weakGrad x 1) * ψ x) := by
      exact RadialPower.ProjectionBoundaryRegularity.weakPartial_integral_compactC1
        hΩ hucoef hgcoef htrans hψ hψc hψs
    fin_cases i
    · change
        (∫ x in euclideanGraphLift χ ⁻¹' Ω,
          u (euclideanGraphLift χ x) *
            (fderiv ℝ φ x) (EuclideanSpace.single 0 1)) =
        -(∫ x in euclideanGraphLift χ ⁻¹' Ω,
          (w.weakGrad (euclideanGraphLift χ x) 0 +
            deriv χ (x 0) * w.weakGrad (euclideanGraphLift χ x) 1) * φ x)
      have hleft :
          (∫ x in euclideanGraphLift χ ⁻¹' Ω,
            u (euclideanGraphLift χ x) *
              (fderiv ℝ φ x) (EuclideanSpace.single 0 1)) =
          ∫ x in Ω, u x * q0 x + (deriv χ (x 0) * u x) * q1 x := by
        calc
          _ = ∫ x in euclideanGraphLift χ ⁻¹' Ω,
              (fun y => u y * q0 y + (deriv χ (y 0) * u y) * q1 y)
                (euclideanGraphLift χ x) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_def, Pi.add_apply]
              rw [(hchain x).1]
              change
                u (euclideanGraphLift χ x) *
                    (q0 (euclideanGraphLift χ x) +
                      deriv χ (x 0) * q1 (euclideanGraphLift χ x)) =
                  u (euclideanGraphLift χ x) * q0 (euclideanGraphLift χ x) +
                    (deriv χ (euclideanGraphLift χ x 0) *
                      u (euclideanGraphLift χ x)) * q1 (euclideanGraphLift χ x)
              rw [(euclideanGraphLift_components χ x).1]
              ring
          _ = _ := graph_integral_comp hΩ hχ1
            (fun y => u y * q0 y + (deriv χ (y 0) * u y) * q1 y)
      have hright :
          (∫ x in euclideanGraphLift χ ⁻¹' Ω,
            (w.weakGrad (euclideanGraphLift χ x) 0 +
              deriv χ (x 0) * w.weakGrad (euclideanGraphLift χ x) 1) * φ x) =
          ∫ x in Ω,
            w.weakGrad x 0 * ψ x +
              (deriv χ (x 0) * w.weakGrad x 1) * ψ x := by
        calc
          _ = ∫ x in euclideanGraphLift χ ⁻¹' Ω,
              (fun y => w.weakGrad y 0 * ψ y +
                (deriv χ (y 0) * w.weakGrad y 1) * ψ y)
                (euclideanGraphLift χ x) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_def, Pi.add_apply]
              rw [hψval, (euclideanGraphLift_components χ x).1]
              ring
          _ = _ := graph_integral_comp hΩ hχ1
            (fun y => w.weakGrad y 0 * ψ y +
              (deriv χ (y 0) * w.weakGrad y 1) * ψ y)
      rw [hleft, hright, integral_add hA hB, integral_add hC hD,
        hweak0, hweakc]
      ring
    · change
        (∫ x in euclideanGraphLift χ ⁻¹' Ω,
          u (euclideanGraphLift χ x) *
            (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) =
        -(∫ x in euclideanGraphLift χ ⁻¹' Ω,
          w.weakGrad (euclideanGraphLift χ x) 1 * φ x)
      have hleft :
          (∫ x in euclideanGraphLift χ ⁻¹' Ω,
            u (euclideanGraphLift χ x) *
              (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) =
          ∫ x in Ω, u x * q1 x := by
        calc
          _ = ∫ x in euclideanGraphLift χ ⁻¹' Ω,
              (fun y => u y * q1 y) (euclideanGraphLift χ x) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_def, Pi.add_apply]
              rw [(hchain x).2]
          _ = _ := graph_integral_comp hΩ hχ1 (fun y => u y * q1 y)
      have hright :
          (∫ x in euclideanGraphLift χ ⁻¹' Ω,
            w.weakGrad (euclideanGraphLift χ x) 1 * φ x) =
          ∫ x in Ω, w.weakGrad x 1 * ψ x := by
        calc
          _ = ∫ x in euclideanGraphLift χ ⁻¹' Ω,
              (fun y => w.weakGrad y 1 * ψ y) (euclideanGraphLift χ x) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_def, Pi.add_apply]
              rw [hψval]
          _ = _ := graph_integral_comp hΩ hχ1
            (fun y => w.weakGrad y 1 * ψ y)
      rw [hleft, hright]
      exact hweak1

theorem graphW12Witness_weakGrad {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    (graphW12Witness hΩ hχ hc w).weakGrad =
      euclideanPullbackGradient χ w.weakGrad := by
  rfl

end RadialPower.ProjectionBoundaryGeometry
