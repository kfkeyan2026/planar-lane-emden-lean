import PaperLogPerturbedEstimate
import PaperLogPairNorm
import RadialMassRatioBijection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)

private theorem center_gradient_bound {m C:ℝ} (hm:2 < m) (hC:0 ≤ C)
    {c:E→ℝ} (hc:AEStronglyMeasurable c volume)
    (hd:∀z,|c z| ≤ C*(1+‖z‖)^(-m)) (a:B)
    {v h:E→ℝ} (hv:DifferentiableAt ℝ v 0) (hh:DifferentiableAt ℝ h 0)
    (he:∀y,v y=bridgePotential (fun z=>c z*(ell z*a z)) y+h y) :
    ‖bridgeGradient (fun z=>c z*(ell z*a z))‖ ≤ ‖gradient h 0‖+‖gradient v 0‖ := by
  let src:=fun z=>c z*(ell z*a z)
  have hs:AEStronglyMeasurable src volume:=hc.mul (continuous_ell.mul a.continuous).aestronglyMeasurable
  obtain ⟨K,hK,hpre⟩:=PaperLogInverseUniformTailPrerequisites m hm
  obtain ⟨hi,hw,hb⟩:=hpre (C*‖a‖) src (mul_nonneg hC (norm_nonneg a)) hs
    (Eventually.of_forall (weighted_bcf_source_envelope m C hC hd a))
  have hpot:=bridgePotential_hasFDerivAt_zero src hs hi (C*‖a‖*K)
    (mul_nonneg (mul_nonneg hC (norm_nonneg _)) hK.le) hb hw
  have heq:bridgePotential src=fun y=>v y-h y:=by
    funext y
    rw [he y,add_sub_cancel_right]
  have hder:=hpot.fderiv
  rw [heq,fderiv_fun_sub hv hh] at hder
  change ‖bridgeGradient src‖ ≤ _
  rw [←innerSL_apply_norm (𝕜:=ℝ),←hder]
  calc
    _ ≤ ‖fderiv ℝ v 0‖+‖fderiv ℝ h 0‖ := norm_sub_le _ _
    _ = _ := by simp only [gradient,LinearIsometryEquiv.norm_map]; rw [add_comm]

/-- Lemma 5.14. The threshold and constant are uniform over all solutions of
the perturbed integral equation. The norm is the supremum of the pointwise
sum. The two gradient terms refer to the unweighted physical functions. -/
theorem lemma_5_14_original {κ m C:ℝ} (hκ:0 < κ) (hm:2 < m)
    (c₁ c₂:ℕ→E→ℝ) (hc₁:∀n,Measurable (c₁ n)) (hc₂:∀n,Measurable (c₂ n))
    (hd₁:∀n z,0 ≤ c₁ n z ∧ c₁ n z ≤ C*(1+‖z‖)^(-m))
    (hd₂:∀n z,0 ≤ c₂ n z ∧ c₂ n z ≤ C*(1+‖z‖)^(-m))
    (hl₁:LocalCoefficientLimit c₁ (radialCoefficientV (massRatioParameter globalSolution κ)))
    (hl₂:LocalCoefficientLimit c₂ (radialCoefficientU (massRatioParameter globalSolution κ))) :
    ∃D:ℝ,0 < D ∧ ∀ᶠ n in atTop,∀ (u v h₁ h₂:E→ℝ),
      InLogPairSpace u v → InLogPairSpace h₁ h₂ →
      DifferentiableAt ℝ v 0 → DifferentiableAt ℝ h₂ 0 →
      (∀y,u y=bridgePotential (fun z=>c₁ n z*v z) y+h₁ y) →
      (∀y,v y=bridgePotential (fun z=>c₂ n z*u z) y+h₂ y) →
      u 0=0 → v 0=0 →
      logPairNorm u v ≤ D*(logPairNorm h₁ h₂+‖gradient h₂ 0‖+‖gradient v 0‖) := by
  have hC:0 ≤ C:=by simpa using (hd₁ 0 0).1.trans (hd₁ 0 0).2
  have h₁abs (n:ℕ) (z:E):|c₁ n z| ≤ C*(1+‖z‖)^(-m):=by
    rw [abs_of_nonneg (hd₁ n z).1]; exact (hd₁ n z).2
  have h₂abs (n:ℕ) (z:E):|c₂ n z| ≤ C*(1+‖z‖)^(-m):=by
    rw [abs_of_nonneg (hd₂ n z).1]; exact (hd₂ n z).2
  obtain ⟨D,hD,hest⟩:=normalized_perturbed_estimate (massRatioParameter_spec globalSolution hκ).1 hm hC c₁ c₂
    (fun n=>(hc₁ n).aestronglyMeasurable) (fun n=>(hc₂ n).aestronglyMeasurable) h₁abs h₂abs hl₁ hl₂
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [hest] with n hn
  intro u v h₁ h₂ hf hh hvD hhD heu hev hu0 hv0
  obtain ⟨f,ha,hb,hfNorm⟩:=hf.normalization
  have he:ell 0≠0:=(zero_lt_one.trans_le (one_le_ell 0)).ne'
  have h0a:f.1 0=0:=(mul_eq_zero.mp ((ha 0).trans hu0)).resolve_left he
  have h0b:f.2 0=0:=(mul_eq_zero.mp ((hb 0).trans hv0)).resolve_left he
  have h1 (y:E):ell y*f.1 y=bridgePotential (fun z=>c₁ n z*(ell z*f.2 z)) y+h₁ y:=by
    simpa only [ha,hb] using heu y
  have h2 (y:E):v y=bridgePotential (fun z=>c₂ n z*(ell z*f.1 z)) y+h₂ y:=by
    simpa only [ha] using hev y
  have hfn:=hn f _ hh.norm_nonneg h0a h0b
    (fun y=>by rw [h1 y,add_sub_cancel_left]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hh.point_bound y))
    (fun y=>by rw [hb y,h2 y,add_sub_cancel_left]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hh.point_bound y))
  have hgn:=center_gradient_bound hm hC (hc₂ n).aestronglyMeasurable (h₂abs n) f.1 hvD hhD h2
  calc
    _ ≤ 2*‖f‖ := hfNorm
    _ ≤ 2*(D*(logPairNorm h₁ h₂+‖bridgeGradient (fun z=>c₂ n z*(ell z*f.1 z))‖)) :=
      mul_le_mul_of_nonneg_left hfn (by norm_num)
    _ ≤ 2*(D*(logPairNorm h₁ h₂+(‖gradient h₂ 0‖+‖gradient v 0‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hgn) hD.le) (by norm_num)
    _ = _ := by ring

end PlanarArxiv.LogInverse
