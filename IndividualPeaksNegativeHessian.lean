import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology
namespace RadialPower.IndividualPeaks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform negativity of the actual derivative of a covector field gives
the quantitative decreasing-gradient pairing along every convex segment. -/
theorem negative_hessian_gradient_pairing {S : Set E} (hS : Convex ℝ S)
    {G : E → E →L[ℝ] ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ}
    (hG : ∀z∈S,HasFDerivAt G (H z) z)
    (hH : ∀z∈S,∀v,(H z v) v ≤ -a*‖v‖^2)
    {x y : E} (hx : x∈S) (hy : y∈S) :
    (G y-G x) (y-x) ≤ -a*‖y-x‖^2 := by
  let v := y-x
  let γ (t : ℝ) := x+t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hmem {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : γ t∈S := by
    have hh := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    convert hh using 1
    dsimp [γ,v]
    module
  let g (t : ℝ) := G (γ t) v
  let g' (t : ℝ) := (H (γ t) v) v
  have hd {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hh := ((hG (γ t) (hmem ht)).comp_hasDerivAt t (hγ t)).clm_apply
      (hasDerivAt_const t v)
    simpa only [g,g',Function.comp_def,ContinuousLinearMap.map_zero,add_zero] using hh
  have hc : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht=>(hd ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hc
    (fun t ht=>hd ⟨ht.1.le,ht.2.le⟩)
  have hh := hH (γ t) (hmem ⟨ht.1.le,ht.2.le⟩) v
  change g' t ≤ -a*‖v‖^2 at hh
  rw [he] at hh
  have hg1 : g 1=G y v := by
    dsimp only [g,γ,v]
    rw [one_smul]
    rw [show x+(y-x)=y by abel]
  have hg0 : g 0=G x v := by simp only [g,γ,zero_smul,add_zero]
  rw [hg1,hg0,sub_zero,div_one] at hh
  exact hh

/-- A uniformly negative Hessian permits at most one critical point. -/
theorem critical_unique_of_negative_hessian {S : Set E} (hS : Convex ℝ S)
    {G : E → E →L[ℝ] ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a)
    (hG : ∀z∈S,HasFDerivAt G (H z) z)
    (hH : ∀z∈S,∀v,(H z v) v ≤ -a*‖v‖^2)
    {x y : E} (hx : x∈S) (hy : y∈S) (hxc : G x=0) (hyc : G y=0) : x=y := by
  have hh := negative_hessian_gradient_pairing hS hG hH hx hy
  rw [hxc,hyc,sub_self,zero_apply] at hh
  have hn2 : ‖y-x‖^2 ≤ 0 := (mul_le_mul_iff_right₀ ha).mp (by nlinarith : a*‖y-x‖^2 ≤ a*0)
  have hn : ‖y-x‖=0 := by nlinarith [sq_nonneg ‖y-x‖,norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

/-- The same coercivity gives the quantitative critical-point displacement
from a reference point whose covector gradient is small. -/
theorem critical_displacement_of_negative_hessian {S : Set E} (hS : Convex ℝ S)
    {G : E → E →L[ℝ] ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a)
    (hG : ∀z∈S,HasFDerivAt G (H z) z)
    (hH : ∀z∈S,∀v,(H z v) v ≤ -a*‖v‖^2)
    {x₀ x : E} (h₀ : x₀∈S) (hx : x∈S) (hxc : G x=0) :
    ‖x-x₀‖ ≤ ‖G x₀‖/a := by
  have hh := negative_hessian_gradient_pairing hS hG hH h₀ hx
  rw [hxc,zero_sub,neg_apply] at hh
  have hu : (G x₀) (x-x₀) ≤ ‖G x₀‖*‖x-x₀‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (G x₀).le_opNorm (x-x₀))
  by_cases he : ‖x-x₀‖=0
  · rw [he]
    exact div_nonneg (norm_nonneg _) ha.le
  · have hn : 0 < ‖x-x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
    apply (le_div_iff₀ ha).mpr
    nlinarith

/-- Negative definiteness implies a trivial Hessian kernel, the exact
finite-dimensional nondegeneracy needed for a strict local maximum. -/
theorem negative_hessian_injective {H : E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a)
    (hH : ∀v,(H v) v ≤ -a*‖v‖^2) : Function.Injective H := by
  intro x y he
  have hv : H (x-y)=0 := by rw [map_sub,he,sub_self]
  have hh := hH (x-y)
  rw [hv,zero_apply] at hh
  have hn2 : ‖x-y‖^2 ≤ 0 := (mul_le_mul_iff_right₀ ha).mp (by nlinarith : a*‖x-y‖^2 ≤ a*0)
  have hn : ‖x-y‖=0 := by nlinarith [sq_nonneg ‖x-y‖,norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end RadialPower.IndividualPeaks
