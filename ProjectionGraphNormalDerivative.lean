import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem fderiv_first_coordinate_C1 {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (x : E) :
    (fderiv ℝ (fun y : E => a (y 0)) x) (EuclideanSpace.single 0 1) = deriv a (x 0) := by
  have hd := ((ha.differentiable one_ne_zero) (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).hasFDerivAt
  have hd' : HasFDerivAt (fun y : E => a (y 0))
      ((fderiv ℝ a (x 0)).comp (EuclideanSpace.proj 0 : E →L[ℝ] ℝ)) x := by
    convert! hd using 1
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  simp

/-- The graph divergence equation genuinely recovers the normal-normal
weak derivative. Only already constructed tangential derivatives and their
mixed counterpart are inputs; the normal derivative is explicitly produced. -/
theorem graph_normal_weak_derivative {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
    {U V XX XY g : E → ℝ}
    (hU : MemLp U 2 (volume.restrict Ω)) (hV : MemLp V 2 (volume.restrict Ω))
    (hXX : MemLp XX 2 (volume.restrict Ω)) (hXY : MemLp XY 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hUx : DeGiorgi.HasWeakPartialDeriv 0 XX U Ω)
    (hVx : DeGiorgi.HasWeakPartialDeriv 0 XY V Ω)
    (hUy : DeGiorgi.HasWeakPartialDeriv 1 XY U Ω)
    (heq : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, (U x-a (x 0)*V x)*(fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
        (-a (x 0)*U x+(1+a (x 0)^2)*V x)*(fderiv ℝ φ x) (EuclideanSpace.single 1 1)) =
          ∫ x in Ω, g x*φ x) :
    MemLp (fun x => (-g x-XX x+deriv a (x 0)*V x+2*a (x 0)*XY x)/(1+a (x 0)^2))
      2 (volume.restrict Ω) ∧
    DeGiorgi.HasWeakPartialDeriv 1
      (fun x => (-g x-XX x+deriv a (x 0)*V x+2*a (x 0)*XY x)/(1+a (x 0)^2)) V Ω := by
  have haP : ContDiff ℝ 1 (fun x : E => a (x 0)) := ha.comp (by fun_prop)
  have hdP : Continuous (fun x : E => deriv a (x 0)) := ha.continuous_deriv_one.comp (by fun_prop)
  obtain ⟨K₀,hK₀⟩ := ha.continuous.bounded_above_of_compact_support hac
  obtain ⟨D,hD⟩ := ha.continuous_deriv_one.bounded_above_of_compact_support hac.deriv
  let K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK (x : E) : |a (x 0)| ≤ K := by
    have hh : |a (x 0)| ≤ K₀ := by simpa only [Real.norm_eq_abs] using hK₀ (x 0)
    exact hh.trans (le_max_left _ _)
  have hda (x : E) : |deriv a (x 0)| ≤ D := by simpa only [Real.norm_eq_abs] using hD (x 0)
  have haU := bounded_continuous_multiplier_memLp haP.continuous hK hU
  have haV := bounded_continuous_multiplier_memLp haP.continuous hK hV
  have haXY := bounded_continuous_multiplier_memLp haP.continuous hK hXY
  have hdV := bounded_continuous_multiplier_memLp hdP hda hV
  have hAV : DeGiorgi.HasWeakPartialDeriv 0
      (fun x => a (x 0)*XY x+deriv a (x 0)*V x) (fun x => a (x 0)*V x) Ω := by
    simpa only [fderiv_first_coordinate_C1 ha] using weakPartial_mul_C1 hΩ hVx haP hV hXY
  let q : E → ℝ := fun x => XX x-(a (x 0)*XY x+deriv a (x 0)*V x)
  have hq : MemLp q 2 (volume.restrict Ω) := hXX.sub (haXY.add hdV)
  have hqx : DeGiorgi.HasWeakPartialDeriv 0 q (fun x => U x-a (x 0)*V x) Ω := by
    simpa only [q,sub_eq_add_neg] using
      weakPartial_add_L2 hUx (weakPartial_neg hAV) hU haV.neg hXX (haXY.add hdV).neg
  have hb (x : E) : |1+a (x 0)^2| ≤ 1+K^2 := by
    rw [abs_of_pos (by positivity)]
    have hs := (sq_le_sq₀ (abs_nonneg (a (x 0))) hK0).mpr (hK x)
    nlinarith [sq_abs (a (x 0))]
  have hbV := bounded_continuous_multiplier_memLp
    (show Continuous (fun x : E => 1+a (x 0)^2) by fun_prop) hb hV
  let F : E → ℝ := fun x => -a (x 0)*U x+(1+a (x 0)^2)*V x
  have hF : MemLp F 2 (volume.restrict Ω) := by
    convert! haU.neg.add hbV using 1
    funext x
    simp [F]
  have hFy : DeGiorgi.HasWeakPartialDeriv 1 (fun x => -g x-q x) F Ω :=
    normal_flux_weak_derivative (hU.sub haV) hF hq hg hqx heq
  have hAUy := weakPartial_mul_transverse_C1 hΩ (by decide : (1 : Fin 2) ≠ 0) hUy ha hU hXY
  have hsum := weakPartial_add_L2 hFy hAUy hF haU (hg.neg.sub hq) haXY
  let N : E → ℝ := fun x => -g x-q x+a (x 0)*XY x
  have hN : MemLp N 2 (volume.restrict Ω) := (hg.neg.sub hq).add haXY
  have hbVy : DeGiorgi.HasWeakPartialDeriv 1 N (fun x => (1+a (x 0)^2)*V x) Ω := by
    convert! hsum using 1
    funext x
    dsimp [F]
    ring
  let b : ℝ → ℝ := fun t => (1+a t^2)⁻¹
  have hbC : ContDiff ℝ 1 b := (contDiff_const.add (ha.pow 2)).inv (fun _ => by positivity)
  have hb1 (x : E) : |b (x 0)| ≤ 1 := by
    dsimp [b]
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (a (x 0))])
  have hG := bounded_continuous_multiplier_memLp (hbC.continuous.comp (by fun_prop)) hb1 hN
  have hBy := weakPartial_mul_transverse_C1 hΩ (by decide : (1 : Fin 2) ≠ 0) hbVy hbC hbV hN
  have he : (fun x : E => b (x 0)*((1+a (x 0)^2)*V x)) = V := by
    funext x
    dsimp [b]
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hformula : (fun x : E => b (x 0)*N x) =
      (fun x => (-g x-XX x+deriv a (x 0)*V x+2*a (x 0)*XY x)/(1+a (x 0)^2)) := by
    funext x
    dsimp [b,N,q]
    ring
  rw [he,hformula] at hBy
  refine ⟨?_,hBy⟩
  rw [← hformula]
  exact hG

end RadialPower.ProjectionBoundaryRegularity
