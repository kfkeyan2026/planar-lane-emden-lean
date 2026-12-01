import PlaneSubharmonicLiouville
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter InnerProductSpace MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace PlaneLiouville

theorem continuous_memLp_top_bound {f : Plane → ℝ} (hf : Continuous f)
    (hb : MemLp f ⊤ volume) : ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C := by
  have ht : eLpNormEssSup f volume < ⊤ := by
    simpa only [eLpNorm_exponent_top] using hb.eLpNorm_lt_top
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  have hae : ∀ᵐ x ∂volume, ‖f x‖ ≤ (C:ℝ) := by
    filter_upwards [hC] with x hx
    exact_mod_cast hx
  have hdense := volume.dense_of_ae hae
  have hc : IsClosed {x | ‖f x‖ ≤ (C:ℝ)} := isClosed_le hf.norm continuous_const
  have he : {x | ‖f x‖ ≤ (C:ℝ)}=univ := hc.closure_eq.symm.trans hdense.closure_eq
  refine ⟨C,C.property,?_⟩
  intro x
  have hx : x ∈ {x | ‖f x‖ ≤ (C:ℝ)} := by rw [he]; trivial
  exact hx

theorem exp_difference_product_nonneg (u v : ℝ) :
    0 ≤ (u-v)*(Real.exp u-Real.exp v) := by
  rcases le_total v u with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.exp_le_exp.mpr h))

theorem exp_difference_product_pos {u v : ℝ} (h : u ≠ v) :
    0 < (u-v)*(Real.exp u-Real.exp v) := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.exp_lt_exp.mpr hlt))
  · exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (Real.exp_lt_exp.mpr hlt))

/-- Original Lemma 2.9 for arbitrary entire plane solutions. The hypothesis
is literal essential boundedness, not a supplied pointwise bound or radiality. -/
theorem manuscript_bounded_component_difference {U V : Plane → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hUE : ∀ x, -Laplacian.laplacian U x=Real.exp (V x))
    (hVE : ∀ x, -Laplacian.laplacian V x=Real.exp (U x))
    (hbounded : MemLp (fun x => U x-V x) ⊤ volume) : U=V := by
  let D : Plane → ℝ := fun x => U x-V x
  have hD : ContDiff ℝ 2 D := hU.sub hV
  have hDE : ∀ x, Laplacian.laplacian D x=Real.exp (U x)-Real.exp (V x) := by
    intro x
    change Laplacian.laplacian (U-V) x=Real.exp (U x)-Real.exp (V x)
    rw [hU.contDiffAt.laplacian_sub hV.contDiffAt]
    linarith [hUE x,hVE x]
  have hG : ∀ x, 0 ≤ (fderiv ℝ D x).hilbertSchmidtInner (fderiv ℝ D x) := by
    intro x
    unfold ContinuousLinearMap.hilbertSchmidtInner
    exact Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)
  have hLap : ∀ x, Laplacian.laplacian (fun y => ‖D y‖^2) x =
      2*((U x-V x)*(Real.exp (U x)-Real.exp (V x)))+
      2*(fderiv ℝ D x).hilbertSchmidtInner (fderiv ℝ D x) := by
    intro x
    rw [hD.contDiffAt.laplacian_norm_sq,hDE x]
    simp only [Real.inner_apply,D]
  have hnon : ∀ x, 0 ≤ Laplacian.laplacian (fun y => ‖D y‖^2) x := by
    intro x
    rw [hLap]
    exact add_nonneg (mul_nonneg (by norm_num) (exp_difference_product_nonneg _ _))
      (mul_nonneg (by norm_num) (hG x))
  obtain ⟨C,hC,hb⟩ := continuous_memLp_top_bound hD.continuous hbounded
  have hconst := bounded_subharmonic_constant (hD.norm_sq ℝ) hnon
    (M:=C^2) (fun x => (sq_le_sq₀ (norm_nonneg _) hC).mpr (hb x))
  have he : (fun y : Plane => ‖D y‖^2)=(fun _ => ‖D 0‖^2) :=
    funext (fun y => hconst y 0)
  funext x
  by_contra hn
  have hpos := exp_difference_product_pos hn
  have hz : Laplacian.laplacian (fun y => ‖D y‖^2) x=0 := by
    rw [he,laplacian_const,Pi.zero_apply]
  rw [hLap] at hz
  linarith [hG x]

end PlaneLiouville

#print axioms PlaneLiouville.continuous_memLp_top_bound
#print axioms PlaneLiouville.exp_difference_product_nonneg
#print axioms PlaneLiouville.exp_difference_product_pos
#print axioms PlaneLiouville.manuscript_bounded_component_difference


