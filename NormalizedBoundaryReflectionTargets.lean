import NormalizedBoundaryKelvinReflection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

def pairReflectionDirection (x y : Plane) : Plane := ‖y-x‖⁻¹ • (y-x)
def pairReflectionLevel (x y : Plane) : ℝ :=
  (⟪pairReflectionDirection x y,x⟫_ℝ + ⟪pairReflectionDirection x y,y⟫_ℝ) / 2

theorem pairReflectionDirection_norm {x y : Plane} (hxy : y ≠ x) :
    ‖pairReflectionDirection x y‖ = 1 := by
  have hn : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  simp only [pairReflectionDirection,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_norm,inv_mul_cancel₀ hn]

theorem pairReflectionDirection_inner_difference {x y : Plane} (hxy : y ≠ x) :
    ⟪pairReflectionDirection x y,y⟫_ℝ - ⟪pairReflectionDirection x y,x⟫_ℝ = ‖y-x‖ := by
  have hn : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← inner_sub_right]
  simp only [pairReflectionDirection,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

theorem pairReflectionLevel_lt {x y : Plane} (hxy : y ≠ x) :
    ⟪pairReflectionDirection x y,x⟫_ℝ < pairReflectionLevel x y := by
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have he := pairReflectionDirection_inner_difference hxy
  dsimp [pairReflectionLevel]
  linarith

theorem planeReflection_pair_parameters {x y : Plane} (hxy : y ≠ x) :
    planeReflection (pairReflectionDirection x y) (pairReflectionLevel x y) x = y := by
  rw [planeReflection_formula (pairReflectionDirection_norm hxy)]
  have he : 2*(pairReflectionLevel x y-⟪pairReflectionDirection x y,x⟫_ℝ) = ‖y-x‖ := by
    dsimp [pairReflectionLevel]
    linarith [pairReflectionDirection_inner_difference hxy]
  rw [he]
  have hn : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  simp only [pairReflectionDirection,smul_smul,mul_inv_cancel₀ hn,one_smul]
  module

theorem pairReflectionDirection_continuousAt {x y : Plane} (hxy : y ≠ x) :
    ContinuousAt (fun z : Plane × Plane => pairReflectionDirection z.1 z.2) (x,y) := by
  have hn : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  exact ((continuous_snd.sub continuous_fst).norm.continuousAt.inv₀ hn).smul
    (continuous_snd.sub continuous_fst).continuousAt

theorem pairReflectionLevel_continuousAt {x y : Plane} (hxy : y ≠ x) :
    ContinuousAt (fun z : Plane × Plane => pairReflectionLevel z.1 z.2) (x,y) :=
  (((pairReflectionDirection_continuousAt hxy).inner continuousAt_fst).add
    ((pairReflectionDirection_continuousAt hxy).inner continuousAt_snd)).div_const 2

theorem pair_parameters_of_reflection {e x : Plane} {s : ℝ} (he : ‖e‖ = 1)
    (hx : ⟪e,x⟫_ℝ < s) :
    pairReflectionDirection x (planeReflection e s x) = e ∧
      pairReflectionLevel x (planeReflection e s x) = s := by
  let t : ℝ := 2*(s-⟪e,x⟫_ℝ)
  have ht : 0 < t := by dsimp [t]; linarith
  have hdiff : planeReflection e s x-x = t • e := by
    rw [planeReflection_formula he]
    dsimp [t]
    module
  have hd : pairReflectionDirection x (planeReflection e s x) = e := by
    unfold pairReflectionDirection
    rw [hdiff,norm_smul,Real.norm_eq_abs,abs_of_pos ht,he,mul_one,smul_smul,
      inv_mul_cancel₀ ht.ne',one_smul]
  refine ⟨hd,?_⟩
  unfold pairReflectionLevel
  rw [hd,planeReflection_coordinate he]
  ring

/-- An open set of admissible reflection directions and an interior plane
parameter produce a fixed target ball, simultaneously for every nearby source
point. This is a geometric identity and continuity argument, not a comparison
hypothesis. -/
theorem reflection_pair_parameters_near {e x₀ : Plane} {s₀ a b : ℝ}
    (he : ‖e‖ = 1) (hx₀ : ⟪e,x₀⟫_ℝ < s₀) (hs₀ : s₀ ∈ Ioo a b)
    {E : Set Plane} (hE : IsOpen E) (heE : e ∈ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball x₀ r,
      ∀ y ∈ Metric.ball (planeReflection e s₀ x₀) r,
        y ≠ x ∧ pairReflectionDirection x y ∈ E ∧ pairReflectionLevel x y ∈ Ioo a b := by
  let y₀ := planeReflection e s₀ x₀
  have hyx : y₀ ≠ x₀ := by
    intro hh
    have hi := planeReflection_coordinate he s₀ x₀
    rw [show planeReflection e s₀ x₀ = x₀ from hh] at hi
    linarith
  have hparams := pair_parameters_of_reflection he hx₀
  have hd : pairReflectionDirection x₀ y₀ ∈ E := by
    simpa only [y₀,hparams.1] using heE
  have hl : pairReflectionLevel x₀ y₀ ∈ Ioo a b := by
    simpa only [y₀,hparams.2] using hs₀
  have hne : ∀ᶠ z : Plane × Plane in 𝓝 (x₀,y₀),z.2 ≠ z.1 :=
    (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds hyx
  have hn := hne.and (((pairReflectionDirection_continuousAt hyx).eventually (hE.mem_nhds hd)).and
    ((pairReflectionLevel_continuousAt hyx).eventually (isOpen_Ioo.mem_nhds hl)))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  exact hball (y := (x,y)) (by
    simpa only [Prod.dist_eq,max_lt_iff] using
      (show dist x x₀ < r ∧ dist y y₀ < r from ⟨hx,hy⟩))

/-- A common reflection travel cone gives a genuine fixed open ball of
simultaneous comparisons for both components. -/
theorem reflection_cone_comparison_ball
    {A E : Set Plane} (hA : IsOpen A) (hE : IsOpen E)
    {u v : Plane → ℝ} {e x₀ : Plane} {s₀ a b : ℝ}
    (he : ‖e‖ = 1) (heE : e ∈ E) (hx₀ : ⟪e,x₀⟫_ℝ < s₀)
    (hs₀ : s₀ ∈ Ioo a b) (hy₀ : planeReflection e s₀ x₀ ∈ A)
    (hcompare : ∀ d ∈ E, ‖d‖ = 1 → ∀ s ∈ Icc a b,
      ∀ x ∈ reflectionCap A d s, u x ≤ u (planeReflection d s x) ∧
        v x ≤ v (planeReflection d s x)) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ Metric.ball (planeReflection e s₀ x₀) η ⊆ A ∧
      ∀ x ∈ A ∩ Metric.ball x₀ r, ∀ y ∈ Metric.ball (planeReflection e s₀ x₀) η,
        u x ≤ u y ∧ v x ≤ v y := by
  obtain ⟨r,hr,hparams⟩ := reflection_pair_parameters_near he hx₀ hs₀ hE heE
  obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp hA _ hy₀
  refine ⟨r,min r t,hr,lt_min hr ht,(Metric.ball_subset_ball (min_le_right _ _)).trans hsub,?_⟩
  intro x hx y hy
  have hp := hparams x hx.2 y (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hc := hcompare (pairReflectionDirection x y) hp.2.1 (pairReflectionDirection_norm hp.1)
    (pairReflectionLevel x y) ⟨hp.2.2.1.le,hp.2.2.2.le⟩ x ⟨hx.1,pairReflectionLevel_lt hp.1⟩
  simpa only [planeReflection_pair_parameters hp.1] using hc

end PlanarPDE.NormalizedBoundary
