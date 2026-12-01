import MatchingCoefficientJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.Matching.C1Algebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem boundAt_inv_of_one_le {g : X → ℝ} {x : X} {D : ℝ}
    (hg : DifferentiableAt ℝ g x) (h1 : 1 ≤ g x) (hD : ‖fderiv ℝ g x‖ ≤ D) :
    BoundAt (fun y => (g y)⁻¹) x (1+D) := by
  have hpos : 0 < g x := zero_lt_one.trans_le h1
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hi : (g x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hi2 : ((g x)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hh := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hg.hasFDerivAt
  refine ⟨hh.differentiableAt,?_,?_⟩
  · rw [abs_of_pos (inv_pos.mpr hpos)]
    linarith
  · change ‖fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ g) x‖ ≤ 1+D
    rw [hh.fderiv,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos))]
    exact (mul_le_mul hi2 hD (norm_nonneg _) zero_le_one).trans (by linarith)

theorem boundAt_ratio_sub_one {a b : X → ℝ} {x : X} {A D : ℝ}
    (ha : BoundAt (fun y => a y-b y) x A)
    (hb : DifferentiableAt ℝ b x) (h1 : 1 ≤ b x)
    (hD : ‖fderiv ℝ b x‖ ≤ D) :
    BoundAt (fun y => a y/b y-1) x (2*A*(1+D)) := by
  have hpos : 0 < b x := zero_lt_one.trans_le h1
  have hh := boundAt_mul ha (boundAt_inv_of_one_le hb h1 hD)
  have hnear : ∀ᶠ y in 𝓝 x, b y ≠ 0 := hb.continuousAt.eventually_ne hpos.ne'
  have heq : (fun y => a y/b y-1) =ᶠ[𝓝 x] (fun y => (a y-b y)*(b y)⁻¹) := by
    filter_upwards [hnear] with y hy
    field_simp
  refine ⟨hh.1.congr_of_eventuallyEq heq,?_,?_⟩
  · change |a x/b x-1| ≤ 2*A*(1+D)
    rw [heq.eq_of_nhds]
    exact hh.2.1
  · rw [heq.fderiv_eq]
    exact hh.2.2

/-- Small variation of the true shifted mass and the common shape imply
the second-order mass-ratio error. The mean-value step is performed here. -/
theorem scalar_mass_ratio_second_order {f : ℝ → ℝ} {a b : X → ℝ}
    {x : X} {E T C D p : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : BoundAt (fun y => a y-T) x (C/p))
    (hb : BoundAt (fun y => b y-T) x (C/p))
    (haE : |a x| ≤ E) (hbE : |b x| ≤ E)
    (hf : ∀ t ∈ Icc (-E) E, DifferentiableAt ℝ f t ∧ ‖fderiv ℝ f t‖ ≤ D/p)
    (hf1 : 1 ≤ f (b x)) :
    BoundAt (fun y => f (a y)/f (b y)-1) x (4*D*C*(1+D*C)/p^2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha' : DifferentiableAt ℝ a x := by
    simpa only [sub_add_cancel] using ha.1.add_const T
  have hb' : DifferentiableAt ℝ b x := by
    simpa only [sub_add_cancel] using hb.1.add_const T
  have hDa : ‖fderiv ℝ a x‖ ≤ C/p := by simpa only [fderiv_sub_const] using ha.2.2
  have hDb : ‖fderiv ℝ b x‖ ≤ C/p := by simpa only [fderiv_sub_const] using hb.2.2
  have ham : a x ∈ Icc (-E) E := abs_le.mp haE
  have hbm : b x ∈ Icc (-E) E := abs_le.mp hbE
  have hfa := (hf _ ham).1.hasFDerivAt.comp x ha'.hasFDerivAt
  have hfb := (hf _ hbm).1.hasFDerivAt.comp x hb'.hasFDerivAt
  have hnorma : ‖fderiv ℝ (fun y => f (a y)) x‖ ≤ D*C/p^2 := by
    change ‖fderiv ℝ (f ∘ a) x‖ ≤ D*C/p^2
    rw [hfa.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hf _ ham).2 hDa (norm_nonneg _) (div_nonneg hD hp0.le)).trans_eq (by ring))
  have hnormb : ‖fderiv ℝ (fun y => f (b y)) x‖ ≤ D*C/p^2 := by
    change ‖fderiv ℝ (f ∘ b) x‖ ≤ D*C/p^2
    rw [hfb.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hf _ hbm).2 hDb (norm_nonneg _) (div_nonneg hD hp0.le)).trans_eq (by ring))
  have hab : |a x-b x| ≤ 2*C/p := by
    have hh := abs_sub (a x-T) (b x-T)
    simp only [sub_sub_sub_cancel_right] at hh
    exact hh.trans ((add_le_add ha.2.1 hb.2.1).trans_eq (by ring))
  have hval : |f (a x)-f (b x)| ≤ 2*D*C/p^2 := by
    have hh := (convex_Icc (-E) E).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2) hbm ham
    change |f (a x)-f (b x)| ≤ (D/p)*|a x-b x| at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hab (div_nonneg hD hp0.le)).trans_eq (by ring))
  have hdiff : BoundAt (fun y => f (a y)-f (b y)) x (2*D*C/p^2) := by
    refine ⟨hfa.differentiableAt.sub hfb.differentiableAt,hval,?_⟩
    change ‖fderiv ℝ (f ∘ a - f ∘ b) x‖ ≤ 2*D*C/p^2
    rw [fderiv_sub hfa.differentiableAt hfb.differentiableAt]
    exact (norm_sub_le _ _).trans ((add_le_add hnorma hnormb).trans_eq (by ring))
  have hnormb' : ‖fderiv ℝ (fun y => f (b y)) x‖ ≤ D*C :=
    hnormb.trans (div_le_self (mul_nonneg hD hC) (by nlinarith))
  have hh := boundAt_ratio_sub_one hdiff hfb.differentiableAt hf1 hnormb'
  convert hh using 1
  ring

end RadialPower.Matching.C1Algebra
