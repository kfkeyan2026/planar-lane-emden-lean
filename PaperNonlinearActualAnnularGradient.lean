import PaperNonlinearActualLaplacianSmall
import NonlinearAnnularGradient
import NonlinearAnnularWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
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

/-- The literal nonlinear corrections obey the manuscript's annular
gradient estimate. The genuine equations supply the Laplacian bound and
C2 representatives, and actual separation controls the full multi-core
weight. The conclusion holds at every positive core radius up to rho. -/
theorem actual_nonlinear_annular_gradient {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0 ≤ Cc) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∀i,∀x:E,0 < ‖x-d.ξ i‖ → ‖x-d.ξ i‖ ≤ ρ →
        ‖x-d.ξ i‖*(‖fderiv ℝ (closedDatumExtension z.1 : E→ℝ) x‖+
          ‖fderiv ℝ (closedDatumExtension z.2 : E→ℝ) x‖) ≤ C*a := by
  obtain ⟨P,D,hP,hD,hLap⟩:=actual_nonlinear_laplacian_small
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc
  obtain ⟨W,hW,hWeight⟩:=actual_core_distance_sq_weight_bound (N:=N) hρ hH hσ.le
  obtain ⟨G,hG,hGradient⟩:=weighted_annular_gradient_bound
  refine ⟨P,2*G*(2*M+D*W),hP,by positivity,?_⟩
  intro d hd z c a F hs hz hc i x hx0 hxρ
  obtain ⟨hu,hv,hlap⟩:=hLap d hd z c hs hz hc
  let w:E→ℝ:=residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  have ha:0 < a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hvalue₁:∀y∈Ω,|closedDatumExtension z.1 y| ≤ 2*M*a:=by
    intro y hy
    rw [closedDatumExtension_apply _ y (subset_closure hy)]
    have hh:|z.1 ⟨y,subset_closure hy⟩| ≤ ‖z‖:=(z.1.norm_coe_le_norm _).trans (norm_fst_le z)
    have hMa:0 ≤ M*a:=by positivity
    linarith
  have hvalue₂:∀y∈Ω,|closedDatumExtension z.2 y| ≤ 2*M*a:=by
    intro y hy
    rw [closedDatumExtension_apply _ y (subset_closure hy)]
    have hh:|z.2 ⟨y,subset_closure hy⟩| ≤ ‖z‖:=(z.2.norm_coe_le_norm _).trans (norm_snd_le z)
    have hMa:0 ≤ M*a:=by positivity
    linarith
  have hwn:∀y∈ball (d.ξ i) (3*ρ),0 ≤ w y:=fun y _=>
    (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) y).1.trans' (by norm_num)
  have hwb:∀y∈ball (d.ξ i) (3*ρ),‖y-d.ξ i‖^2*w y ≤ W:=
    hWeight d.p d.κ d.hp.le (hk₀.trans_le d.hκ.1) (fun j=>(d.z j).1)
      (fun j=>(d.hz j).1) d.ξ (hsep d.ξ d.hξ) i
  have hL₁:∀y∈Ω,|Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) y| ≤ D*a*w y:=
    fun y hy=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hlap y hy)
  have hL₂:∀y∈Ω,|Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) y| ≤ D*a*w y:=
    fun y hy=>(le_add_of_nonneg_left (abs_nonneg _)).trans (hlap y hy)
  have h1:=hGradient (d.ξ i) (closedDatumExtension z.1) w hρ
    (by positivity : 0 ≤ 2*M*a) (by positivity : 0 ≤ D*a) hW.le
    (hinside d.ξ d.hξ i) hu hvalue₁ hwn hwb hL₁ x hx0 hxρ
  have h2:=hGradient (d.ξ i) (closedDatumExtension z.2) w hρ
    (by positivity : 0 ≤ 2*M*a) (by positivity : 0 ≤ D*a) hW.le
    (hinside d.ξ d.hξ i) hv hvalue₂ hwn hwb hL₂ x hx0 hxρ
  nlinarith only [h1,h2]

end PlanarArxiv.Construction
