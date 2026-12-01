import IndividualPeaksSharpInnerError
import PaperIndividualPeaksActualInnerError

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_total_finite_profile_sharp_inner_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀ R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
        let eU:=fun y:E=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)-sol.u ‖y‖
        let eV:=fun y:E=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)-sol.v ‖y‖
        MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
        ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
        ∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖ ≤
            C*d.p*ε^η := by
  obtain ⟨P,C,hP,hC,herr⟩:=actual_total_finite_profile_inner_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hR
  refine ⟨P,C*(Real.exp H+2),hP,by positivity,?_⟩
  intro d hp a i L δ A B ε sol eU eV
  have he:=herr d hp a i
  refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
  have hrate:0≤concentrationRate d.κ:=
    (concentrationRate_compact_bounds hk₀ d.hκ).1.le.trans (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have hp1:1≤d.p:=d.hp.le
  have hp0:0<d.p:=lt_trans zero_lt_one d.hp
  have hε:0<ε:=Real.exp_pos _
  have hε1:ε≤1:=Real.exp_le_one_iff.mpr (by nlinarith)
  have hεη:0≤ε^η:=(Real.rpow_pos_of_pos hε _).le
  have h1:ε≤ε^η:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε1 hη1.le
  have h2:ε^(m-2)≤ε^η:=Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hd:δ≤Real.exp H*ε:=by
    have ht:=(abs_le.mp (d.hz i).1).1
    dsimp [δ,L,ε]
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd':δ≤Real.exp H*ε^η:=hd.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos H).le)
  have hs:δ+ε^(m-2)+d.p*ε^η≤(Real.exp H+2)*d.p*ε^η:=by
    have hpη:=mul_le_mul_of_nonneg_right hp1 hεη
    have hHpη:=mul_le_mul_of_nonneg_left hpη (Real.exp_pos H).le
    nlinarith only [hd',h2,hpη,hHpη]
  intro y hy n hn
  exact (he.2.2.2 y hy n hn).trans (by
    calc
      C*(δ+ε^(m-2)+d.p*ε^η)≤C*((Real.exp H+2)*d.p*ε^η):=mul_le_mul_of_nonneg_left hs hC.le
      _=C*(Real.exp H+2)*d.p*ε^η:=by ring)

end PlanarArxiv.Construction
