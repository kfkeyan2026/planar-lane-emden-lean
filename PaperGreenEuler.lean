import PaperGreenAttainment
import PaperGreenEnergy
import PaperGreenInterior
import PaperGreenReciprocity
import LeastEnergyDualEuler
import LeastEnergyWeakEulerRegularity
import LeastEnergyUnitIntegral
import LeastEnergyAttainedIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory Metric Filter InnerProductSpace PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open PlanarPDE.GreenQuotient DifferentialGeometry.Analysis
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p q : ℝ} (hp : 2≤p) (hq : 2≤q)

private theorem hconj {a : ℝ} (ha : 2≤a) : (a+1).HolderConjugate ((a+1)/a) := by
  apply Real.holderConjugate_iff.mpr
  have ha0 : 0<a := by linarith
  have ha1 : 0<a+1 := by linarith
  exact ⟨by linarith,by field_simp; ring⟩

theorem normalized_classical_pair (hconn : IsPreconnected D.region) :
    Nonempty (EulerDirichletPair D p q (quotient D hg p q hp hq)) := by
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
  let : Fact (1 ≤ ENNReal.ofReal (p+1)) := ⟨quotient_target_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (p+1)) :=
    (hconj hp).symm.ennrealOfReal
  let : ENNReal.HolderConjugate (ENNReal.ofReal (q+1)) (ENNReal.ofReal ((q+1)/q)) :=
    (hconj hq).ennrealOfReal
  let T := operator D hg hp hq
  let A := operator D hg hq hp
  let S := quotient D hg p q hp hq
  let k := S^((p+1)/p)
  obtain ⟨f,hn,hfn,hS,hf,hTf,_⟩ := nonnegative_minimizer D hg hp hq
  obtain ⟨g,heg,heV⟩ := normalized_minimizer_dual_euler μ (hconj hp).symm (hconj hq)
    T A (operator_injective D hg hp hq) (reciprocity D hg hp hq) f hS hfn hn hf hTf
  let U := potential D hg f
  let W := potential D hg g
  let V := fun x=>k*W x
  obtain ⟨hUc,hUz⟩ := continuous_zero_boundary D hg hp f
  obtain ⟨hWc,hWz⟩ := continuous_zero_boundary D hg hq g
  have hVc : Continuous V := continuous_const.mul hWc
  have hp0 : 0<p := by linarith
  have hdiff : (p+1)/p-1=1/p := by field_simp; ring
  have hgU : g =ᵐ[μ] fun x=>(U x)^q := by
    filter_upwards [heg,operator_ae D hg hp hq f] with x h1 h2
    exact h1.trans (by rw [add_sub_cancel_right]; exact congrArg (·^q) h2)
  have hVe : (fun x=>(f x)^(1/p)) =ᵐ[μ] V := by
    filter_upwards [heV,operator_ae D hg hq hp g] with x h1 h2
    change f x^(1/p)=k*W x
    rw [hdiff] at h1
    exact h1.trans (congrArg (k*·) h2)
  have hfV : f =ᵐ[μ] fun x=>(V x)^p := by
    filter_upwards [hVe,hf] with x hv hx
    rw [←hv,←Real.rpow_mul hx,one_div_mul_cancel hp0.ne',Real.rpow_one]
  have hUn : ∀ᵐ x ∂μ,0≤U x := by
    filter_upwards [hTf,operator_ae D hg hp hq f] with x hx he
    exact hx.trans_eq he
  have hVn : ∀ᵐ x ∂μ,0≤V x := by
    filter_upwards [hVe,hf] with x he hx
    exact he ▸ Real.rpow_nonneg hx _
  have hUpos := continuousOn_nonneg_of_ae_nonneg D.isOpen hUc.continuousOn hUn
  have hVpos := continuousOn_nonneg_of_ae_nonneg D.isOpen hVc.continuousOn hVn
  have hIn : (∫x in D.region,(U x)^(q+1))=1 :=
    unit_lp_norm_power_integral (by linarith : 0<q+1) (T f) hn (operator_ae D hg hp hq f).symm hUn
  have hU1 : ContDiffOn ℝ 1 U D.region := interior_C1 D hg hp f hfV
    (hVc.continuousOn.rpow_const (fun _ _=>Or.inr hp0.le))
  have hW1 := interior_C1 D hg hq g hgU
    (hUc.continuousOn.rpow_const (fun _ _=>Or.inr (by linarith)))
  have hV1 : ContDiffOn ℝ 1 V D.region := contDiffOn_const.mul hW1
  have hVp : ContDiffOn ℝ 1 (fun x=>(V x)^p) D.region := by
    apply ((max_rpow_contDiff_one (by linarith : 1<p)).comp_contDiffOn hV1).congr
    intro x hx
    simp only [Function.comp_apply,max_eq_left (hVpos x hx)]
  have hUq : ContDiffOn ℝ 1 (fun x=>(U x)^q) D.region := by
    apply ((max_rpow_contDiff_one (by linarith : 1<q)).comp_contDiffOn hU1).congr
    intro x hx
    change (U x)^q = (max (U x) 0)^q
    rw [max_eq_left (show 0 ≤ U x from hUpos x hx)]
  obtain ⟨hU2,hUeq⟩ := potential_classical D hg hp f hfV hVp
  obtain ⟨hW2,hWeq⟩ := potential_classical D hg hq g hgU hUq
  have hV2 : ContDiffOn ℝ 2 V D.region := contDiffOn_const.mul hW2
  have hVeq (x : P) (hx : x∈D.region) : -Laplacian.laplacian V x=k*(U x)^q := by
    have hL : Laplacian.laplacian V x = k*Laplacian.laplacian W x := by
      convert! laplacian_smul k ((hW2 x hx).contDiffAt (D.isOpen.mem_nhds hx)) using 1
    rw [hL,neg_mul_eq_mul_neg,hWeq x hx]
  have hpos := normalized_euler_strict_positive D hconn hp hq hS hU2 hV2 hUpos hVpos hUeq hVeq hIn
  refine ⟨{ u0 := U
            v0 := V
            continuous_u0 := hUc.continuousOn
            continuous_v0 := hVc.continuousOn
            smooth_u0 := fun x hx=>(hU2 x hx).contDiffAt (D.isOpen.mem_nhds hx)
            smooth_v0 := fun x hx=>(hV2 x hx).contDiffAt (D.isOpen.mem_nhds hx)
            positive_u0 := fun x hx=>(hpos x hx).1
            positive_v0 := fun x hx=>(hpos x hx).2
            boundary_u0 := fun _ hx=>hUz hx
            boundary_v0 := ?_
            equation_u0 := hUeq
            equation_v0 := hVeq
            normalized := hIn }⟩
  intro x hx
  change k * potential D hg g x = 0
  rw [hWz hx,mul_zero]

theorem least_energy_attained (hconn : IsPreconnected D.region) :
    ∃ w : Solution D p q, IsLeastEnergy w ∧
      solutionEnergy w = (quotient D hg p q hp hq)^(1/(1-(1/(p+1)+1/(q+1)))) := by
  obtain ⟨A⟩ := normalized_classical_pair D hg hp hq hconn
  let S := quotient D hg p q hp hq
  have hS := ((lemma_2_3 D hg).choose_spec.2.1 p q hp hq).1
  let z := A.toSolution hp hq hS
  let t := S^((p+1)/(p*q-1))
  obtain ⟨ht,_,_,_,hen⟩ := euler_scaling_factors hp hq hS
  obtain ⟨_,hEV,hVU⟩ := LevelTest.solution_energy D (by linarith : 1<p) (by linarith : 1<q) z
  have he : (fun x=>(z.u x)^(q+1)) =ᵐ[μ] (fun x=>t^(q+1)*(A.u0 x)^(q+1)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact Real.mul_rpow ht.le (A.positive_u0 x hx).le
  have hEn : solutionEnergy z = S^(1/(1-(1/(p+1)+1/(q+1)))) := by
    rw [solutionEnergy,hEV,hVU,integral_congr_ae he,integral_const_mul,A.normalized,mul_one]
    exact hen
  exact ⟨z,fun w=>hEn.le.trans (positive_solution_energy_lower D hg hp hq w),hEn⟩

end PlanarArxiv.GreenOperator
