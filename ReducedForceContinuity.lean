import ReducedVectorPohozaev
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory

namespace RadialPower.ReducedEquations

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nonlinearForce_continuous_of_joint_circle
    {T : Type*} [TopologicalSpace T]
    (p q : T → ℝ)
    (u v : T → E → ℝ)
    (ξ : T → E)
    (R : ℝ)
    (hp : Continuous p)
    (hq : Continuous q)
    (hp_pos : ∀ t, 0 < p t)
    (hq_pos : ∀ t, 0 < q t)
    (hu : Continuous
      (fun s : T × ℝ => u s.1 (ξ s.1 + R • circleNormal s.2)))
    (hv : Continuous
      (fun s : T × ℝ => v s.1 (ξ s.1 + R • circleNormal s.2)))
    (hDu : Continuous
      (fun s : T × ℝ =>
        DeGiorgi.smoothGradField (u s.1)
          (ξ s.1 + R • circleNormal s.2)))
    (hDv : Continuous
      (fun s : T × ℝ =>
        DeGiorgi.smoothGradField (v s.1)
          (ξ s.1 + R • circleNormal s.2))) :
    Continuous
      (fun t => nonlinearForce (p t) (q t) (u t) (v t) (ξ t) R) := by
  have hp1 : Continuous (fun s : T × ℝ => p s.1 + 1) :=
    (hp.comp continuous_fst).fun_add continuous_const
  have hq1 : Continuous (fun s : T × ℝ => q s.1 + 1) :=
    (hq.comp continuous_fst).fun_add continuous_const
  have hp1_pos : ∀ s : T × ℝ, 0 < p s.1 + 1 :=
    fun s => add_pos (hp_pos s.1) zero_lt_one
  have hq1_pos : ∀ s : T × ℝ, 0 < q s.1 + 1 :=
    fun s => add_pos (hq_pos s.1) zero_lt_one
  have hu_pow : Continuous
      (fun s : T × ℝ =>
        (max (u s.1 (ξ s.1 + R • circleNormal s.2)) 0) ^
          (q s.1 + 1)) :=
    (hu.max continuous_const).rpow hq1
      (fun s => Or.inr (hq1_pos s))
  have hv_pow : Continuous
      (fun s : T × ℝ =>
        (max (v s.1 (ξ s.1 + R • circleNormal s.2)) 0) ^
          (p s.1 + 1)) :=
    (hv.max continuous_const).rpow hp1
      (fun s => Or.inr (hp1_pos s))
  have henergy : Continuous
      (fun s : T × ℝ =>
        nonlinearEnergy (p s.1) (q s.1) (u s.1) (v s.1)
          (ξ s.1 + R • circleNormal s.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    unfold nonlinearEnergy
    exact (hu_pow.continuousAt.div hq1.continuousAt (ne_of_gt (hq1_pos s))).add
      (hv_pow.continuousAt.div hp1.continuousAt (ne_of_gt (hp1_pos s)))
  have hn : Continuous (fun s : T × ℝ => circleNormal s.2) :=
    circleNormal_continuous.comp continuous_snd
  have hstress : Continuous
      (fun s : T × ℝ =>
        crossStress
          (DeGiorgi.smoothGradField (u s.1)
            (ξ s.1 + R • circleNormal s.2))
          (DeGiorgi.smoothGradField (v s.1)
            (ξ s.1 + R • circleNormal s.2))
          (circleNormal s.2)) := by
    simpa only [crossStress] using
      (((hDv.inner (𝕜 := ℝ) hn).fun_smul hDu).fun_add
        ((hDu.inner (𝕜 := ℝ) hn).fun_smul hDv)).fun_sub
          ((hDu.inner (𝕜 := ℝ) hDv).fun_smul hn)
  let F : T → ℝ → E := fun t θ =>
    crossStress
      (DeGiorgi.smoothGradField (u t) (ξ t + R • circleNormal θ))
      (DeGiorgi.smoothGradField (v t) (ξ t + R • circleNormal θ))
      (circleNormal θ) +
    nonlinearEnergy (p t) (q t) (u t) (v t)
      (ξ t + R • circleNormal θ) • circleNormal θ
  have hF : Continuous F.uncurry := by
    change Continuous
      (fun s : T × ℝ =>
        crossStress
          (DeGiorgi.smoothGradField (u s.1)
            (ξ s.1 + R • circleNormal s.2))
          (DeGiorgi.smoothGradField (v s.1)
            (ξ s.1 + R • circleNormal s.2))
          (circleNormal s.2) +
        nonlinearEnergy (p s.1) (q s.1) (u s.1) (v s.1)
          (ξ s.1 + R • circleNormal s.2) • circleNormal s.2)
    exact hstress.fun_add (henergy.fun_smul hn)
  have hIntegral :
      Continuous (fun t => ∫ θ in -Real.pi..Real.pi, F t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF (-Real.pi) Real.pi
  change Continuous
    (fun t => R • ∫ θ in -Real.pi..Real.pi, F t θ)
  exact hIntegral.fun_const_smul R

end RadialPower.ReducedEquations
