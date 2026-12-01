import PaperLogLimitEstimate
import PaperLogInverseOperatorConvergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)
local notation "X" => (B × B)

def LocalCoefficientLimit (c:ℕ→E→ℝ) (b:E→ℝ) : Prop :=
  ∀ R η:ℝ,0 < R → 0 < η → ∀ᶠ n in atTop,∀ z:E,‖z‖ ≤ R → |c n z-b z| ≤ η

theorem limit_coefficient_decay {c:ℕ→E→ℝ} {b:E→ℝ} {m C:ℝ}
    (hd:∀n z,|c n z| ≤ C*(1+‖z‖)^(-m)) (hlim:LocalCoefficientLimit c b) :
    ∀z,|b z| ≤ C*(1+‖z‖)^(-m) := by
  intro z
  have ht:Tendsto (fun n=>c n z) atTop (𝓝 (b z)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim (‖z‖+1) (ε/2) (by positivity) (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn z (by linarith)).trans_lt (half_lt_self hε)
  exact le_of_tendsto ht.abs (Eventually.of_forall (fun n=>hd n z))

theorem physical_bcf_bound {f:B} {M:ℝ} (hf:‖f‖ ≤ M) (y:E) :
    |ell y*f y| ≤ M*ell y := by
  have he:0 ≤ ell y:=le_trans zero_le_one (one_le_ell y)
  have hn:|f y| ≤ ‖f‖:=by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
  rw [abs_mul,abs_of_nonneg he,mul_comm]
  exact mul_le_mul_of_nonneg_right (hn.trans hf) he

private theorem residual_bound {c b:E→ℝ} {f g k:B} {H ε M:ℝ}
    (hrep:∀y,k y=bridgePotential (fun z=>b z*(ell z*g z)) y/ell y)
    (herror:∀y,|ell y*f y-bridgePotential (fun z=>c z*(ell z*g z)) y| ≤ H*ell y)
    (hdiff:∀y,|bridgePotential (fun z=>c z*(ell z*g z)) y-
      bridgePotential (fun z=>b z*(ell z*g z)) y| ≤ ε*M*ell y)
    (hpos:0 ≤ H+ε*M) : ‖f-k‖ ≤ H+ε*M := by
  apply (BoundedContinuousFunction.norm_le hpos).mpr
  intro y
  have he:0 < ell y:=zero_lt_one.trans_le (one_le_ell y)
  change |f y-k y| ≤ _
  rw [hrep,sub_div' he.ne',abs_div,abs_of_pos he,div_le_iff₀ he]
  calc
    _ ≤ |ell y*f y-bridgePotential (fun z=>c z*(ell z*g z)) y|+
        |bridgePotential (fun z=>c z*(ell z*g z)) y-bridgePotential (fun z=>b z*(ell z*g z)) y| := by
          rw [mul_comm (f y)]
          exact abs_sub_le _ _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add (herror y) (hdiff y)

theorem normalized_perturbed_estimate {s m C:ℝ} (hs:s∈finiteMassParameters globalSolution)
    (hm:2 < m) (hC:0 ≤ C) (c₁ c₂:ℕ→E→ℝ)
    (hc₁:∀n,AEStronglyMeasurable (c₁ n) volume) (hc₂:∀n,AEStronglyMeasurable (c₂ n) volume)
    (hd₁:∀n z,|c₁ n z| ≤ C*(1+‖z‖)^(-m)) (hd₂:∀n z,|c₂ n z| ≤ C*(1+‖z‖)^(-m))
    (hl₁:LocalCoefficientLimit c₁ (radialCoefficientV s))
    (hl₂:LocalCoefficientLimit c₂ (radialCoefficientU s)) :
    ∃D:ℝ,0 < D ∧ ∀ᶠ n in atTop,∀ (f:X) (H:ℝ),0 ≤ H → f.1 0=0 → f.2 0=0 →
      (∀y,|ell y*f.1 y-bridgePotential (fun z=>c₁ n z*(ell z*f.2 z)) y| ≤ H*ell y) →
      (∀y,|ell y*f.2 y-bridgePotential (fun z=>c₂ n z*(ell z*f.1 z)) y| ≤ H*ell y) →
      ‖f‖ ≤ D*(H+‖bridgeGradient (fun z=>c₂ n z*(ell z*f.1 z))‖) := by
  have hV:=limit_coefficient_decay hd₁ hl₁
  have hU:=limit_coefficient_decay hd₂ hl₂
  obtain ⟨K,_hK,hrep,D,hD,hest⟩:=limit_weighted_estimate hs hm hC hU hV
  obtain ⟨hu,hv⟩:=radial_coefficients_C1 s
  let ε:ℝ:=(4*D)⁻¹
  have hε:0 < ε:=inv_pos.mpr (by positivity)
  have hval₁:=PaperLogInverseOperatorConvergence m C hm hC c₁ _ hc₁ hv.continuous.aestronglyMeasurable hd₁ hV hl₁ ε hε
  have hval₂:=PaperLogInverseOperatorConvergence m C hm hC c₂ _ hc₂ hu.continuous.aestronglyMeasurable hd₂ hU hl₂ ε hε
  have hgrad:=PaperLogInverseGradientConvergence m C hm hC c₂ _ hc₂ hu.continuous.aestronglyMeasurable hd₂ hU hl₂ ε hε
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [hval₁,hval₂,hgrad] with n hn₁ hn₂ hnG
  intro f H hH hf hg he₁ he₂
  have hfst:‖f.1‖ ≤ ‖f‖:=le_max_left _ _
  have hsnd:‖f.2‖ ≤ ‖f‖:=le_max_right _ _
  have hfm:=(continuous_ell.mul f.1.continuous).aestronglyMeasurable (μ:=volume)
  have hgm:=(continuous_ell.mul f.2.continuous).aestronglyMeasurable (μ:=volume)
  have hb:0 ≤ H+ε*‖f‖:=add_nonneg hH (mul_nonneg hε.le (norm_nonneg _))
  have h1:=residual_bound (fun y=>(hrep f y).1) he₁
    (hn₁ ‖f‖ _ (norm_nonneg _) hgm (physical_bcf_bound hsnd)) hb
  have h2:=residual_bound (fun y=>(hrep f y).2) he₂
    (hn₂ ‖f‖ _ (norm_nonneg _) hfm (physical_bcf_bound hfst)) hb
  have hr:‖f-K f‖ ≤ H+ε*‖f‖:=max_le h1 h2
  let g:=bridgeGradient (fun z=>c₂ n z*(ell z*f.1 z))
  let b:=bridgeGradient (fun z=>radialCoefficientU s z*(ell z*f.1 z))
  have he:‖g-b‖ ≤ ε*‖f‖:=hnG ‖f‖ _ (norm_nonneg _) hfm (physical_bcf_bound hfst)
  have hg':‖b‖ ≤ ‖g‖+ε*‖f‖:=by
    calc
      ‖b‖ = ‖b-g+g‖ := by rw [sub_add_cancel]
      _ ≤ ‖b-g‖+‖g‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev]; linarith
  have h0:‖f‖ ≤ D*((H+ε*‖f‖)+(‖g‖+ε*‖f‖)):=(hest f hf hg).trans
    (mul_le_mul_of_nonneg_left (add_le_add hr hg') hD.le)
  have hc:D*ε=1/4:=by dsimp [ε]; field_simp
  change ‖f‖ ≤ 2*D*(H+‖g‖)
  nlinarith only [h0,congrArg (fun t:ℝ=>t*‖f‖) hc]

end PlanarArxiv.LogInverse
