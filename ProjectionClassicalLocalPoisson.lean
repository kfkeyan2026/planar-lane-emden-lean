import ProjectionClassicalLocalExtension
import ProjectionSobolevWitnessCongr

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionWeak
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Local comparison of a genuine weak Poisson solution with a globally C2
representative. The actual pointwise Laplacian is recovered by compact tests
and the fundamental lemma, not supplied as a target hypothesis. -/
theorem poisson_eq_laplacian_of_local_ae {Ω B : Set V}
    (hΩ : IsOpen Ω) (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hBΩ : B ⊆ Ω)
    {f P g : V → ℝ} (hf : ContinuousOn f Ω) (hP : IsH01Poisson Ω f P)
    (hg : ContDiff ℝ 2 g) (ha : P =ᵐ[volume.restrict B] g) :
    EqOn (fun x => -Laplacian.laplacian g x) f B := by
  let wP := hP.1.1.someWitness
  let wB := DeGiorgi.MemW1pWitness.restrict hB hBΩ wP
  let wg := witnessCongrAE wB ha
  have hLc : Continuous (Laplacian.laplacian g) :=
    continuous_iff_continuousAt.mpr (fun _ => hg.contDiffAt.continuousAt_laplacian)
  have hc : ContinuousOn (fun x => -Laplacian.laplacian g x-f x) B :=
    hLc.neg.continuousOn.sub (hf.mono hBΩ)
  have hae : (fun x => -Laplacian.laplacian g x-f x) =ᵐ[volume.restrict B] (fun _ => 0) := by
    change ∀ᵐ x ∂volume.restrict B, -Laplacian.laplacian g x-f x=0
    rw [ae_restrict_iff' hB.measurableSet]
    apply hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact hc.locallyIntegrableOn hB.measurableSet
    · intro φ hφ hφc hφs
      have hbtest : DeGiorgi.IsSmoothTestOn B φ := ⟨hφ,hφc,hφs⟩
      have hotest : DeGiorgi.IsSmoothTestOn Ω φ := ⟨hφ,hφc,hφs.trans hBΩ⟩
      have hw := hP.2 wP φ (DeGiorgi.smoothTest_memH01 hΩ hotest)
        (DeGiorgi.smoothTestWitness hΩ hotest)
      have hz (x : V) (hx : x ∉ B) : φ x=0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
      have hgφ (x : V) (hx : x ∉ B) : DeGiorgi.smoothGradField φ x=0 := by
        have hh := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hφs h))
        ext i
        simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,hh,zero_apply,PiLp.zero_apply]
      have hlB := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (fun x hx => show ⟪wP.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ=0 by rw [hgφ x hx,inner_zero_right])
      have hlΩ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (fun x hx => show ⟪wP.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ=0 by
          rw [hgφ x (fun h => hx (hBΩ h)),inner_zero_right])
      have hrB := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (fun x hx => show f x*φ x=0 by rw [hz x hx,mul_zero])
      have hrΩ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (fun x hx => show f x*φ x=0 by rw [hz x (fun h => hx (hBΩ h)),mul_zero])
      have hclass := witness_laplacian_test hB hBb hg wg hbtest
      have hsame : (∫ x in B, (-Laplacian.laplacian g x)*φ x) = ∫ x in B,f x*φ x := by
        calc
          _ = ∫ x in B, ⟪wP.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ := hclass.symm
          _ = ∫ x in Ω, ⟪wP.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ := hlB.trans hlΩ.symm
          _ = ∫ x in Ω, f x*φ x := hw.2
          _ = ∫ x in B, f x*φ x := hrΩ.trans hrB.symm
      have hiL : IntegrableOn (fun x => (-Laplacian.laplacian g x)*φ x) B :=
        ((hLc.neg.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left).integrableOn
      have hiR : IntegrableOn (fun x => f x*φ x) B := hw.1.mono_set hBΩ
      have hzero : ∀ x, x ∉ B → φ x • (-Laplacian.laplacian g x-f x)=0 := by
        intro x hx; rw [hz x hx,zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hzero]
      simp_rw [smul_eq_mul,mul_sub,mul_comm (φ _)]
      rw [integral_sub hiL hiR,hsame,sub_self]
  have he := Measure.eqOn_open_of_ae_eq hae hB hc continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (he hx)

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
