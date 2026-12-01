import NonlinearInteriorH2
import PaperNonlinearActualInnerC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine inner H2 smallness for the actual nonlinear correction.
The same correction's value/gradient/Laplacian estimates supply the compact
Poisson estimate; no quantitative Hessian hypothesis remains. -/
theorem actual_nonlinear_inner_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let v:=fun y:E=>closedDatumExtension z.1 (d.ξ i+δ•y)
      let w:=fun y:E=>closedDatumExtension z.2 (d.ξ i+δ•y)
      ContDiffOn ℝ 2 v (ball 0 (3*R)) ∧ ContDiffOn ℝ 2 w (ball 0 (3*R)) ∧
      HasActualW22Bound v (ball 0 R) (C*a) ∧ HasActualW22Bound w (ball 0 R) (C*a) := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hOne⟩ := actual_nonlinear_inner_C1_holder
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc
    (R:=3*R) (α:=1/2) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨P₂,D,hP₂,hD,hLap⟩ := actual_nonlinear_laplacian_small
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc
  obtain ⟨B,hB,hLocal⟩ := local_ball_w22_uniform hR
  let W:=Real.exp (2*H)+N*Real.exp (4*H)
  have hW:0 < W:=by dsimp [W]; positivity
  refine ⟨P₁+P₂,B*(C₁+D*W),by positivity,by positivity,?_⟩
  intro d hd z c a F hs hz hc i δ v w
  obtain ⟨hmap,hc1,_⟩ := hOne d (by linarith) z c hs hz hc i
  obtain ⟨hu,hv,hlap⟩ := hLap d (by linarith) z c hs hz hc
  have ha:0 < a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hδ:0 < δ:=Real.exp_pos _
  have hmap' : MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (3*R)) Ω :=
    fun y hy => hmap (ball_subset_ball (by linarith) hy)
  have hv2 : ContDiffOn ℝ 2 v (ball 0 (3*R)) :=
    hu.comp (by fun_prop) hmap'
  have hw2 : ContDiffOn ℝ 2 w (ball 0 (3*R)) :=
    hv.comp (by fun_prop) hmap'
  have hwgt (y:E) : δ^2*residualWeight σ
      (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ y ≤ W :=
    actual_rescaled_weight_bound (by linarith [d.hp]) (hk₀.trans_le d.hκ.1)
      (by linarith) (fun j=>(d.z j).1) (fun j=>(d.hz j).1) d.ξ i y
  have hpairLap (y:E) (hy:y∈ball 0 (3*R)) :
      |Laplacian.laplacian v y|+|Laplacian.laplacian w y| ≤ D*W*a := by
    change |Laplacian.laplacian (fun x=>closedDatumExtension z.1 (d.ξ i+δ•x)) y|+
      |Laplacian.laplacian (fun x=>closedDatumExtension z.2 (d.ξ i+δ•x)) y| ≤ _
    rw [laplacian_translate_rescale _ _ hδ.ne',laplacian_translate_rescale _ _ hδ.ne',
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    have hh := mul_le_mul_of_nonneg_left (hlap _ (hmap' hy)) (sq_nonneg δ)
    have hh' := mul_le_mul_of_nonneg_left (hwgt (d.ξ i+δ•y)) (mul_nonneg hD.le ha.le)
    nlinarith only [hh,hh']
  have hsmall (y:E) (hy:y∈ball 0 (3*R)) :
      (|v y| ≤ (C₁+D*W)*a ∧ ‖fderiv ℝ v y‖ ≤ (C₁+D*W)*a ∧
        |Laplacian.laplacian v y| ≤ (C₁+D*W)*a) ∧
      (|w y| ≤ (C₁+D*W)*a ∧ ‖fderiv ℝ w y‖ ≤ (C₁+D*W)*a ∧
        |Laplacian.laplacian w y| ≤ (C₁+D*W)*a) := by
    have hh := hc1 y (ball_subset_closedBall hy)
    change |v y|+‖fderiv ℝ v y‖+(|w y|+‖fderiv ℝ w y‖) ≤ C₁*a at hh
    have hl := hpairLap y hy
    have hx := mul_nonneg (mul_nonneg hD.le hW.le) ha.le
    have hx' := mul_nonneg hC₁.le ha.le
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    all_goals nlinarith only [hh,hl,hx,hx',abs_nonneg (v y),abs_nonneg (w y),
      norm_nonneg (fderiv ℝ v y),norm_nonneg (fderiv ℝ w y),
      abs_nonneg (Laplacian.laplacian v y),abs_nonneg (Laplacian.laplacian w y)]
  refine ⟨hv2,hw2,?_,?_⟩
  · simpa only [mul_assoc] using hLocal v hv2 (by positivity) (fun y hy=>(hsmall y hy).1)
  · simpa only [mul_assoc] using hLocal w hw2 (by positivity) (fun y hy=>(hsmall y hy).2)

end PlanarArxiv.Construction
