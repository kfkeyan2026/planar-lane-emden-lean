import NecessaryPotentialLogBound
import NecessaryActualMatching
import PlanarBoundedDifference

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_poisson_log_correction_bounded {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀x,0 ≤ f x) (hP : ∀x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x=>Real.exp (u x)))
    {A b:ℝ} (hA:0 ≤ A) (hb:2 < b)
    (hdec : ∀x,f x ≤ A/(1+‖x‖)^b) :
    ∃C:ℝ,0 ≤ C ∧ ∀x:E,
      |u x+((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖)| ≤ C := by
  obtain ⟨c,hc⟩ := actual_poisson_constant_representation hu hf hi hn hP hei
  let fc : ℂ→ℝ := fun z=>f (SignedGreen.planeComplex.symm z)
  have hfc : Continuous fc := hf.comp SignedGreen.planeComplex.symm.continuous
  have hfi : Integrable fc :=
    SignedGreen.planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have hfn : ∀z,0 ≤ fc z := fun z=>hn _
  have hfd : ∀z,fc z ≤ A/(1+‖z‖)^b := by
    intro z
    simpa only [fc,SignedGreen.planeComplex.symm.norm_map] using hdec (SignedGreen.planeComplex.symm z)
  have hfb : ∀z,fc z ≤ A := by
    intro z
    apply (hfd z).trans
    have hp : 1 ≤ (1+‖z‖)^b :=
      Real.one_le_rpow (by linarith [norm_nonneg z]) (by linarith)
    exact (div_le_self hA hp)
  have hlog := polynomial_decay_log_moment hfc hfn hA hb hfd
  obtain ⟨C,hC,hbound⟩ := renormalized_potential_log_correction_bounded hfc hfi hfn hA hfb hlog
  have hmass : (∫z,fc z)=∫y,f y :=
    SignedGreen.planeComplex.symm.measurePreserving.integral_comp
      SignedGreen.planeComplex.symm.toHomeomorph.measurableEmbedding f
  refine ⟨|c|+C,add_nonneg (abs_nonneg _) hC,fun x=>?_⟩
  rw [hc x,planarRenormalizedPotential_eq_complex]
  have hh := hbound (SignedGreen.planeComplex x)
  rw [hmass,SignedGreen.planeComplex.norm_map] at hh
  calc
    _ = |c+(renormalizedLogPotential fc (SignedGreen.planeComplex x)+
      ((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖))| := by congr 1; ring
    _ ≤ |c|+|renormalizedLogPotential fc (SignedGreen.planeComplex x)+
      ((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖)| := abs_add_le _ _
    _ ≤ |c|+C := add_le_add le_rfl hh

/-- Equality of the actual finite masses forces synchronization. Polynomial
decay and bounded component difference are proved internally, with no radial
classification or bounded-difference hypothesis. -/
theorem actual_finite_mass_equal_mass_synchronized {u v:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hpu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x=>Real.exp (u x)))
    (hiv:Integrable (fun x=>Real.exp (v x)))
    (hmass : (∫y,Real.exp (u y))/(2*Real.pi)=(∫y,Real.exp (v y))/(2*Real.pi)) :
    u=v := by
  obtain ⟨A,b,hA,hb,hd⟩ := actual_finite_mass_entire_pair_decay hu hv hpu hpv hiu hiv
  obtain ⟨Cu,hCu,hbu⟩ := actual_poisson_log_correction_bounded hu
    (Real.continuous_exp.comp hv.continuous) hiv (fun x=>(Real.exp_pos _).le)
    hpu hiu hA.le hb (fun x=>(hd x).2)
  obtain ⟨Cv,hCv,hbv⟩ := actual_poisson_log_correction_bounded hv
    (Real.continuous_exp.comp hu.continuous) hiu (fun x=>(Real.exp_pos _).le)
    hpv hiv hA.le hb (fun x=>(hd x).1)
  apply PlaneLiouville.manuscript_bounded_component_difference hu hv hpu hpv
  apply memLp_top_of_bound (hu.continuous.sub hv.continuous).aestronglyMeasurable (Cu+Cv)
  exact Eventually.of_forall fun x=>by
    have h1 := hbu x
    have h2 := hbv x
    simp only [Function.comp_apply] at h1 h2
    rw [hmass] at h2
    change |u x-v x| ≤ Cu+Cv
    calc
      |u x-v x| = |(u x+((∫y,Real.exp (v y))/(2*Real.pi))*Real.log (1+‖x‖))-
        (v x+((∫y,Real.exp (v y))/(2*Real.pi))*Real.log (1+‖x‖))| := by congr 1; ring
      _ ≤ _ := by
        have hh := abs_sub_le
          (u x+((∫y,Real.exp (v y))/(2*Real.pi))*Real.log (1+‖x‖)) 0
          (v x+((∫y,Real.exp (v y))/(2*Real.pi))*Real.log (1+‖x‖))
        simp only [sub_zero,zero_sub,abs_neg] at hh
        exact hh.trans (add_le_add h1 h2)

end RadialPower.ReversePohozaev

namespace RadialPower.LocalDefects.ActualNecessaryLimits
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D:PlanarPDE.Domain} {s:PositiveLocalSequence D} {U V:E→ℝ} {κ:ℝ}

theorem synchronized_iff (h:ActualNecessaryLimits s U V κ)
    (hU:ContDiff ℝ 2 U) (hV:ContDiff ℝ 2 V) : U=V ↔ κ=1 := by
  constructor
  · intro he
    have hh : 2*(1+κ)=2*(1+κ⁻¹) := by
      rw [←h.mass_u,←h.mass_v,he]
    have hκ : κ≠0 := h.ratio_pos.ne'
    have hi : κ*κ⁻¹=1 := mul_inv_cancel₀ hκ
    have hs := congrArg (fun t:ℝ=>t*κ) hh
    nlinarith [h.ratio_pos]
  · intro he
    apply ReversePohozaev.actual_finite_mass_equal_mass_synchronized hU hV
      h.equation_u h.equation_v h.integrable_u h.integrable_v
    change entireSourceMass U=entireSourceMass V
    rw [h.mass_u,h.mass_v,he]
    norm_num

end RadialPower.LocalDefects.ActualNecessaryLimits
