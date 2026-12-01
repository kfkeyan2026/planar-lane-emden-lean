import NonlinearExteriorLaplacian
import PaperNonlinearActualLaplacianSmall
import NonlinearAnnularWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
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

/-- On every region a fixed distance from all actual centers, both values
and the literal Laplacians of the same correction are uniformly small.
The estimate applies arbitrarily close to the physical boundary from inside. -/
theorem actual_nonlinear_exterior_laplacian_small {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀  ≤  k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0  ≤  H) (hCg:0  ≤  Cg) (hCr:0  ≤  Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ  ≤  2) (hη:0 < η) (hη1:η < 1) (hηm:η  ≤  m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|  ≤  1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0  ≤  Cc) (hr:0<r) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P  ≤  d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖  ≤  M*a → (∑j,|c j|)  ≤  Cc*a/d.p →
      ContDiffOn ℝ 2 (closedDatumExtension z.1) Ω ∧
      ContDiffOn ℝ 2 (closedDatumExtension z.2) Ω ∧
      ∀x∈Ω,(∀i,r ≤ ‖x-d.ξ i‖)→
        |closedDatumExtension z.1 x|+|closedDatumExtension z.2 x|+
          |Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) x|+
          |Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) x| ≤ C*a := by
  obtain ⟨P,D,hP,hD,hLap⟩ := actual_nonlinear_laplacian_small hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ
    hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc
  let B:ℝ:=1+(N:ℝ)/r^2
  have hB:0<B := by dsimp [B]; positivity
  refine ⟨P,2*M+D*B,hP,by positivity,?_⟩
  intro d hp z c a F hs hz hc
  obtain ⟨hu,hv,hlap⟩ := hLap d hp z c hs hz hc
  refine ⟨hu,hv,?_⟩
  intro x hx hdist
  have ha:0 ≤ a := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hw := residualWeight_exterior_bound hσ.le hr
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) (fun _=>Real.exp_pos _) d.ξ hdist
  have hL := (hlap x hx).trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hD.le ha))
  have hv1:|closedDatumExtension z.1 x| ≤ M*a := by
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (z.1.norm_coe_le_norm _).trans ((norm_fst_le z).trans hz)
  have hv2:|closedDatumExtension z.2 x| ≤ M*a := by
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (z.2.norm_coe_le_norm _).trans ((norm_snd_le z).trans hz)
  change _ ≤ D*a*B at hL
  nlinarith only [hL,hv1,hv2]

end PlanarArxiv.Construction

