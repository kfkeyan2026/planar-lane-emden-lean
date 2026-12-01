import SharpPhysicalMomentLift
import SharpRadialMomentSymmetry
import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SharpInverse
open ProjectedLinear LinearInverse RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem cutoff_translation_moments (i j:Fin 2):
    (∫x:E,Real.exp (equalProfile ‖x‖)*momentCutoff x*translationMode i x*translationMode j x)=
      if i=j then momentNormalization/2 else 0:=by
  let a:ℝ→ℝ:=fun r=>Real.exp (equalProfile r)*momentRadialBump r/(8+r^2)^2
  have h1: (fun x:E=>Real.exp (equalProfile ‖x‖)*momentCutoff x*translationMode i x*translationMode j x)=
      (fun x:E=>a ‖x‖*x i*x j):=by
    funext x
    dsimp [a,momentCutoff,translationMode]
    field_simp
  have h2:(fun x:E=>a ‖x‖*(x 0)^2)=momentDensity:=by
    funext x
    dsimp [a,momentDensity,momentCutoff,translationMode]
    field_simp
  rw [h1,radial_coordinate_moment,h2]
  simp only [momentNormalization]
  congr 1
  ring

theorem momentLift_inner_coordinates {δ:ℝ} (hδ:0 < δ) (ξ y:E) (j:Fin 2):
    momentLift δ ξ j (ξ+δ • y)=momentCutoff y*translationMode j y/momentNormalization:=by
  simp only [momentLift,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]

theorem same_center_moment {δ ρ:ℝ} (hδ:0 < δ) (hscale:2*δ ≤ ρ)
    {χ:ℝ→ℝ} (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (ξ:E) (i j:Fin 2):
    (∫x:E,translationTestingWeight χ δ ξ i x*(momentLift δ ξ j x+momentLift δ ξ j x))=
      if i=j then 1 else 0:=by
  have hδ0:δ≠0:=hδ.ne'
  have hpoint (y:E):
      translationTestingWeight χ δ ξ i (ξ+δ • y)*
        (momentLift δ ξ j (ξ+δ • y)+momentLift δ ξ j (ξ+δ • y))=
      δ⁻¹^2*(2/momentNormalization)*
        (Real.exp (equalProfile ‖y‖)*momentCutoff y*translationMode i y*translationMode j y):=by
    have hy:δ⁻¹ • (ξ+δ • y-ξ)=y:=by
      rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ0,one_smul]
    have hn:‖ξ+δ • y-ξ‖=δ*‖y‖:=by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    simp_rw [momentLift_inner_coordinates hδ]
    simp only [translationTestingWeight,hy,hn]
    by_cases hτ:momentCutoff y=0
    · simp [hτ]
    · have hb:‖y‖ ≤ 3/2:=by
        simpa only [mem_closedBall,dist_zero_right] using momentCutoff_support (subset_closure hτ)
      have hc:χ (δ*‖y‖)=1:=hone _ (mul_nonneg hδ.le (norm_nonneg _)) (by nlinarith)
      rw [hc]
      dsimp [translationMode]
      ring
  rw [plane_integral_affine_scale _ hδ ξ]
  simp_rw [hpoint]
  rw [integral_const_mul,cutoff_translation_moments]
  split_ifs
  · field_simp [hδ0,momentNormalization_pos.ne']
  · simp

theorem other_center_moment_integrand_zero {δ ε ρ:ℝ} (_hρ:0 < ρ)
    (hε:0 < ε) (hscale:2*ε ≤ ρ) {χ:ℝ→ℝ}
    (hcut:∀s,3*ρ ≤ s→χ s=0) {ξ ζ:E}
    (hdis:Disjoint (ball ξ (4*ρ)) (ball ζ (4*ρ))) (i j:Fin 2) (x:E):
    translationTestingWeight χ δ ξ i x*(momentLift ε ζ j x+momentLift ε ζ j x)=0:=by
  by_cases hl:momentLift ε ζ j x=0
  · simp only [hl,add_zero,mul_zero]
  have hx:x∈ball ζ ρ:=momentLift_support_inner hε hscale ζ j (subset_closure hl)
  have hz:x∈ball ζ (4*ρ):=ball_subset_ball (by linarith) hx
  have hn:x∉ball ξ (4*ρ):=fun hh=>Set.disjoint_left.mp hdis hh hz
  have hd:4*ρ ≤ ‖x-ξ‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hn
  simp only [translationTestingWeight,hcut _ (by linarith : 3*ρ ≤ ‖x-ξ‖),zero_mul]

/-- Exact prescribed moment against the original physical Q, with the
original-domain integral obtained from true interior support. -/
theorem physical_prescribed_moment {N:ℕ} {Ω:Set E} {χ:ℝ→ℝ} {ρ:ℝ}
    (hρ:0 < ρ) (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1)
    (hcut:∀s,3*ρ ≤ s→χ s=0) (δ:Fin N→ℝ) (hδ:∀i,0 < δ i)
    (hscale:∀i,2*δ i ≤ ρ) (ξ:Fin N→E) (hinside:∀i,ball (ξ i) ρ⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i j:Fin N×Fin 2):
    (∫x in Ω,translationTestingWeight χ (δ i.1) (ξ i.1) i.2 x*
      (momentLift (δ j.1) (ξ j.1) j.2 x+momentLift (δ j.1) (ξ j.1) j.2 x))=
        if i=j then 1 else 0:=by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · by_cases hij:i.1=j.1
    · rw [hij,same_center_moment (hδ j.1) (hscale j.1) hone]
      congr 1
      exact propext ⟨fun hh=>Prod.ext hij hh,fun hh=>congrArg Prod.snd hh⟩
    · simp_rw [other_center_moment_integrand_zero hρ (hδ j.1) (hscale j.1) hcut (hsep _ _ hij)]
      simp only [integral_zero,if_neg (show i≠j from fun hh=>hij (congrArg Prod.fst hh))]
  · intro x hx
    rw [momentLift_zero_outside_domain (hδ j.1) (hscale j.1) (hinside j.1) j.2 hx]
    simp

end RadialPower.SharpInverse
