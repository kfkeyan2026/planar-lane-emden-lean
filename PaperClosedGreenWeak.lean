import PaperGreenReciprocity
import PaperC2HarmonicLiftC1
import LinearWeakGreenTesting
import ProjectionPoissonAETransfer
import SignedGreenRoughPoissonEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
local notation "r" => ENNReal.ofReal (((2:ℝ)+1)/2)
local notation "s" => ENNReal.ofReal ((2:ℝ)+1)
local instance finiteDomainMeasure : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance sourceExponent : Fact (1 ≤ r) := ⟨by norm_num⟩
local instance rowExponent : Fact (1 ≤ s) := ⟨by norm_num⟩
local instance conjugateExponent : ENNReal.HolderConjugate r s := by
  have h : (((2:ℝ)+1)/2).HolderConjugate ((2:ℝ)+1) := by
    rw [Real.holderConjugate_iff]
    norm_num
  exact h.ennrealOfReal
local instance reverseConjugateExponent : ENNReal.HolderConjugate s r :=
  (conjugateExponent).symm
variable (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)

/-- Actual kernel transposition on the original C2 domain. -/
theorem potential_transposition (f g : Lp ℝ r μ) :
    (∫ x in D.region, potential D hg f x * g x) =
      ∫ x in D.region, f x * potential D hg g x := by
  have he := reciprocity D hg (by norm_num : (2:ℝ)≤2) (by norm_num : (2:ℝ)≤2) f g
  rw [realLpPairing_apply, realLpPairing_apply] at he
  calc
    _ = ∫ x in D.region, operator D hg (by norm_num : (2:ℝ)≤2)
        (by norm_num : (2:ℝ)≤2) f x * g x :=
      integral_congr_ae ((operator_ae D hg (by norm_num : (2:ℝ)≤2)
        (by norm_num : (2:ℝ)≤2) f).mono fun x hx => congrArg (fun z => z*g x) hx.symm)
    _ = _ := he
    _ = _ := integral_congr_ae ((operator_ae D hg (by norm_num : (2:ℝ)≤2)
      (by norm_num : (2:ℝ)≤2) g).mono fun x hx => congrArg (fun z => f x*z) hx)

/-- The actual Green potential of continuous data is a genuine all-H01
Dirichlet solution. Transposition identifies it with the variational inverse;
no classical second derivative is asserted for merely continuous data. -/
theorem continuous_source_green_isH01 (k : Lp ℝ r μ) {f : E → ℝ}
    (hk : k =ᵐ[μ] f) (hf : ContinuousOn f (closure D.region)) :
    IsH01Poisson D.region f (potential D hg k) := by
  let U := potential D hg k
  have hUc := (continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) k).1
  have hU2 := ClassicalH01.continuous_closed_memLp D hUc.continuousOn (2 : ENNReal)
  have hf2 := ClassicalH01.continuous_closed_memLp D hf (2 : ENNReal)
  obtain ⟨w,hw,_⟩ := RadialPower.SignedGreen.l2_poisson_exists_unique D.isOpen
    (D.compact.isBounded.subset subset_closure) hf2
  have hw2 := hw.1.1.someWitness.memLp
  have he : (fun x => w x-U x) =ᵐ[μ] (0 : E → ℝ) := by
    change ∀ᵐ x ∂μ, w x-U x=0
    rw [ae_restrict_iff' D.isOpen.measurableSet]
    apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hw2.sub hU2).locallyIntegrable (by norm_num))
    · intro φ hφ hc hs
      have hφr := ClassicalH01.continuous_closed_memLp D hφ.continuous.continuousOn r
      let l := hφr.toLp φ
      have hl : l =ᵐ[μ] φ := hφr.coeFn_toLp
      let V := potential D hg l
      obtain ⟨hVc,hVz⟩ := continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) l
      obtain ⟨hVi,hVΔ⟩ := potential_classical D hg (by norm_num : (2:ℝ)≤2) l hl
        (hφ.of_le (by norm_cast)).contDiffOn
      have hVw : IsH01Poisson D.region φ V := BoundaryRegularity.signed_C2_isH01Poisson
        D hg hVc.continuousOn hVz
        (fun x hx => (hVi x hx).contDiffAt (D.isOpen.mem_nhds hx))
        hφ.continuous.continuousOn hVΔ
      have ht := (isH01Poisson_reciprocity hw hVw).2.2
      have hrp := potential_transposition D hg k l
      have hlhs : (∫ x in D.region, U x*φ x) = ∫ x in D.region, f x*V x := by
        calc
          _ = ∫ x in D.region, U x*l x :=
            integral_congr_ae (hl.mono fun x hx => congrArg (fun z => U x*z) hx.symm)
          _ = _ := hrp
          _ = _ := integral_congr_ae (hk.mono fun x hx => congrArg (fun z => z*V x) hx)
      have hφ2 := ClassicalH01.continuous_closed_memLp D hφ.continuous.continuousOn (2 : ENNReal)
      have hout : ∀ x, x ∉ D.region → φ x • (w x-U x)=0 := by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)),zero_smul]
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      simp only [smul_eq_mul,mul_sub]
      have hiw : IntegrableOn (fun x => φ x*w x) D.region := hφ2.integrable_mul hw2
      have hiU : IntegrableOn (fun x => φ x*U x) D.region := hφ2.integrable_mul hU2
      rw [integral_sub hiw hiU]
      have hh : (∫ x in D.region, φ x*U x) = ∫ x in D.region, f x*V x := by
        simpa only [mul_comm] using hlhs
      rw [hh,←ht,sub_self]
  exact hw.congr_ae (he.mono fun x hx => sub_eq_zero.mp hx)

end PlanarArxiv.GreenOperator
