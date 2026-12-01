import ReducedFiniteC1Perturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem normalized_add_gradient_bound {f v g:E→ℝ} {x:E} {p:ℝ}
    (hp:0≤p) (hf:ContDiffAt ℝ 1 (fun y=>p*f y) x) (hv:ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y=>p*(f y+v y)) x ∧
    ‖DeGiorgi.smoothGradField (fun y=>p*(f y+v y)) x-DeGiorgi.smoothGradField g x‖≤
      ‖DeGiorgi.smoothGradField (fun y=>p*f y) x-DeGiorgi.smoothGradField g x‖+
        p*‖fderiv ℝ v x‖ := by
  have he:(fun y=>p*(f y+v y))=(fun y=>p*f y+p*v y):=by funext y; ring
  rw [he]
  refine ⟨hf.add (contDiffAt_const.mul hv),?_⟩
  rw [smoothGradField_sub_norm_eq_fderiv,smoothGradField_sub_norm_eq_fderiv]
  have hd:fderiv ℝ (fun y=>p*f y+p*v y) x=
      fderiv ℝ (fun y=>p*f y) x+p • fderiv ℝ v x:=by
    erw [fderiv_add (hf.differentiableAt (by norm_num))
      ((contDiffAt_const.mul hv).differentiableAt (by norm_num)),
      fderiv_const_mul (hv.differentiableAt (by norm_num))]
  rw [hd]
  have he':fderiv ℝ (fun y=>p*f y) x+p • fderiv ℝ v x-fderiv ℝ g x=
      (fderiv ℝ (fun y=>p*f y) x-fderiv ℝ g x)+p • fderiv ℝ v x:=by abel
  rw [he']
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp])

theorem smoothGradField_continuousAlong {f:E→ℝ} {γ:ℝ→E} (hγ:Continuous γ)
    (hf:∀t,ContDiffAt ℝ 1 f (γ t)) :
    Continuous (fun t=>DeGiorgi.smoothGradField f (γ t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd:ContinuousAt (fderiv ℝ f) (γ t):=(hf t).continuousAt_fderiv (by norm_num)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).continuousAt.comp
    (continuousAt_pi.mpr (fun _=>((hd.clm_apply continuousAt_const).comp hγ.continuousAt)))

end RadialPower.ReducedEquations
