import PaperNonlinearActualLaplacianSmall
import NonlinearInnerPoisson
import LinearPhysicalScaleBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine nonlinear correction has a uniform C1,alpha smallness
bound on every fixed inner ball. Its containing physical ball, scaled
Laplacian, C2 representatives and actual Frechet derivatives are derived;
no higher Lp regularity or target derivative estimate is assumed. -/
theorem actual_nonlinear_inner_C1_holder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc R α:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0 ≤ Cc)
    (hR:0 < R) (hα:0 < α) (hα1:α < 1) :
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
      MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (8*R)) Ω ∧
      (∀y∈closedBall (0:E) R,|v y|+‖fderiv ℝ v y‖+
        (|w y|+‖fderiv ℝ w y‖) ≤ C*a) ∧
      (∀y∈closedBall (0:E) R,∀y'∈closedBall (0:E) R,
        ‖fderiv ℝ v y-fderiv ℝ v y'‖+‖fderiv ℝ w y-fderiv ℝ w y'‖ ≤
          C*a*‖y-y'‖^α) := by
  obtain ⟨PL,D,hPL,hD,hLap⟩:=actual_nonlinear_laplacian_small
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc
  have hlam:0 < k₀/(2*(1+k₁)):=
    (concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨PS,hPS,hScale⟩:=uniform_physical_scale_small (d:=ρ/(2*R)) («E»:=H) hlam (by positivity)
  obtain ⟨G,hG,hInner⟩:=scaled_poisson_C1_holder hR hα hα1
  let W:=Real.exp (2*H)+N*Real.exp (4*H)
  have hW:0 < W:=by dsimp [W]; positivity
  refine ⟨PL+PS,2*G*(M+D*W),by positivity,by positivity,?_⟩
  intro d hd z c a F hs hz hc i δ v w
  obtain ⟨hu,hv,hlap⟩:=hLap d (by linarith) z c hs hz hc
  have ha:0 < a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hδ:0 < δ:=Real.exp_pos _
  have hδsmall:δ ≤ ρ/(2*R):=(hScale d.p (concentrationRate d.κ) (d.z i).1
    (by linarith) (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
  have hmap:MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (8*R)) Ω:=by
    intro y hy
    apply hinside d.ξ d.hξ i
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hyR:‖y‖ < 8*R:=by simpa only [mem_ball,dist_zero_right] using hy
    have hds:= (le_div_iff₀ (show 0 < 2*R by positivity)).mp hδsmall
    have hh:=mul_lt_mul_of_pos_left hyR hδ
    nlinarith only [hds,hh]
  have hweight:∀y:E,δ^2*residualWeight σ
      (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ y ≤ W:=
    fun y=>actual_rescaled_weight_bound (by linarith [d.hp]) (hk₀.trans_le d.hκ.1)
      (by linarith) (fun j=>(d.z j).1) (fun j=>(d.hz j).1) d.ξ i y
  let T:=(M+D*W)*a
  have hT:0 ≤ T:=by dsimp [T]; positivity
  have hMa:M*a ≤ T:=by dsimp [T]; nlinarith only [mul_nonneg (mul_nonneg hD.le hW.le) ha.le]
  have hDa:D*a*W ≤ T:=by dsimp [T]; nlinarith only [mul_nonneg hM.le ha.le]
  have hvalue₁:∀y∈Ω,|closedDatumExtension z.1 y| ≤ T:=by
    intro y hy
    rw [closedDatumExtension_apply _ y (subset_closure hy)]
    exact (((z.1.norm_coe_le_norm _).trans (norm_fst_le z)).trans hz).trans hMa
  have hvalue₂:∀y∈Ω,|closedDatumExtension z.2 y| ≤ T:=by
    intro y hy
    rw [closedDatumExtension_apply _ y (subset_closure hy)]
    exact (((z.2.norm_coe_le_norm _).trans (norm_snd_le z)).trans hz).trans hMa
  have hl:∀y∈Ω,δ^2*(|Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) y|+
      |Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) y|) ≤ T:=by
    intro y hy
    have h1:=mul_le_mul_of_nonneg_left (hlap y hy) (sq_nonneg δ)
    have h2:=mul_le_mul_of_nonneg_left (hweight y) (mul_nonneg hD.le ha.le)
    nlinarith only [h1,h2,hDa]
  have hl₁:∀y∈Ω,δ^2*|Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) y| ≤ T:=by
    intro y hy
    nlinarith only [hl y hy,mul_nonneg (sq_nonneg δ)
      (abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) y))]
  have hl₂:∀y∈Ω,δ^2*|Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) y| ≤ T:=by
    intro y hy
    nlinarith only [hl y hy,mul_nonneg (sq_nonneg δ)
      (abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) y))]
  have h1:=hInner (closedDatumExtension z.1) (d.ξ i) hδ hT hu hmap hvalue₁ hl₁
  have h2:=hInner (closedDatumExtension z.2) (d.ξ i) hδ hT hv hmap hvalue₂ hl₂
  refine ⟨hmap,?_,?_⟩
  · intro y hy
    have h1':|v y|+‖fderiv ℝ v y‖ ≤ G*T:=h1.1 y hy
    have h2':|w y|+‖fderiv ℝ w y‖ ≤ G*T:=h2.1 y hy
    dsimp only [T] at h1' h2'
    nlinarith only [h1',h2']
  · intro y hy y' hy'
    have h1':‖fderiv ℝ v y-fderiv ℝ v y'‖ ≤ G*T*‖y-y'‖^α:=h1.2 y hy y' hy'
    have h2':‖fderiv ℝ w y-fderiv ℝ w y'‖ ≤ G*T*‖y-y'‖^α:=h2.2 y hy y' hy'
    dsimp only [T] at h1' h2'
    nlinarith only [h1',h2']

end PlanarArxiv.Construction
