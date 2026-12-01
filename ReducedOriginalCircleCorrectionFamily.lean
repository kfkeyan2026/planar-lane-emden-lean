import ReducedOriginalCorrectionJointFamily
import ReducedOriginalCircleCorrectionData
import ReducedCorrectionCircleOperatorBound
import ReducedActualCorrectionJointC1
import ReducedActualCorrectionMovingGradient
import CorrectionNeighborhoodFamilyC1
import CorrectionOriginalRadiusSupply
import CorrectionActualFamilyParameterPoisson
import TransportOriginalCurveData
import TransportCorrectionPointwiseBounds
import CorrectionConstructDifferentialData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual Residual.Spatial Matching MatchingGreen LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same original correction family has jointly C1 circle jets, genuine
full configuration derivatives, and a uniform operator bound derived from
Proposition 4.3. Original compact-boundary points retain actual ambient
derivatives. All constants and thresholds precede p and the selected family. -/
theorem original_correction_circle_family {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : ContDiff ℝ ∞ ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    let Kplus:=cthickening (ρ/16) K
    ∃H Cg P M Ccorr Cbound:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Ccorr ∧ 0 < Cbound ∧
      ∀p≥P,
      ∃d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
      ∃z:(Icc k₀ k₁×K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁×K)→(Fin N×Fin 2→ℝ),
        Continuous z ∧ Continuous c ∧
        (∀t,‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
      ∃a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr,
        (∀t,(a t).φ=closedDatumExtension (z t).1 ∧ (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t) ∧
        ∀κ:Icc k₀ k₁,
        ∃Za:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ),
          (∀ξ:K,Za ξ=(z (κ,ξ),c (κ,ξ))) ∧ ContDiffOn ℝ 1 Za (interior Kplus) ∧
          (∀ξ∈K,ContDiffAt ℝ 1 Za ξ) ∧
          ∀j:Fin N,
          let F:(Fin N→E)×ℝ→ForceCircleJet := fun z =>
            actualForceCircleJet (fun ξ:Fin N→E => ξ j) (3*ρ)
              (fun ξ => closedDatumExtension (Za ξ).1.1)
              (fun ξ => closedDatumExtension (Za ξ).1.2) z.1 z.2
          ContDiffOn ℝ 1 F (K×ˢ(univ:Set ℝ)) ∧
            ContinuousOn (movingParameterDerivative F) (K×ˢ(univ:Set ℝ)) ∧
            (∀ξ∈K,∀θ:ℝ,HasFDerivAt (fun β => F (β,θ))
              (movingParameterDerivative F (ξ,θ)) ξ) ∧
            ∀ξ∈K,∀θ:ℝ,‖movingParameterDerivative F (ξ,θ)‖ ≤
              (2*(N:ℝ))*(Cbound*p*(Real.exp (-(p*concentrationRate κ)))^η) := by
  classical
  intro Kplus
  obtain ⟨H,Cg,P,M,Ccorr,Cbound,hH,hCg,hP,hM,hCcorr,hCbound,hFamily⟩ :=
    original_correction_transport_joint_family hΩ hb hgraph hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  refine ⟨H,Cg,P,M,Ccorr,Cbound,hH,hCg,hP,hM,hCcorr,hCbound,?_⟩
  intro p hp
  have hp0 : 0<p := hP.trans_le hp
  obtain ⟨d,hdp,hdk,hdx,z,c,hz,hc,hsmall,a,ha,hAmbient⟩ := hFamily p hp
  refine ⟨d,hdp,hdk,hdx,z,c,hz,hc,hsmall,a,ha,?_⟩
  intro κ
  obtain ⟨Za,hZa,hZaC,hZaAt,hJoint,hMixed,hData⟩ := hAmbient κ
  refine ⟨Za,hZa,hZaC,hZaAt,?_⟩
  intro j F
  obtain ⟨hF,hDF,hdF⟩ := original_circle_correction_parameter_jets hρ hinside hsep Za
    (fun ξ hξ => hJoint ⟨ξ,hξ⟩) j
  refine ⟨hF,hDF,hdF,?_⟩
  intro ξ hξ θ
  let ξK : K := ⟨ξ,hξ⟩
  let ε : ℝ := (Real.exp (-(p*concentrationRate κ)))^η
  have hcoord (i:Fin N) (k:Fin 2) :
      ActualCoordinateEstimates Za ζ ξ i k ρ (Cbound*p*ε) (Cbound*ε) := by
    obtain ⟨D,hDw,hDdw,hDdc,hbd⟩ := hData ξK i k
    have hh := differential_data_actual_coordinate_estimates D hρ
      (by simpa only [hdx] using hinside ξ hξ)
      (by simpa only [hdx] using hsep ξ hξ) Za
      (by simpa only [hdx] using hZaAt ξ hξ)
      (by simpa only [hdx] using hDw) (by simpa only [hdx] using hDdw)
      (by simpa only [hdx] using hDdc) (Cbound*p*ε) (Cbound*ε)
      (by simpa only [hdx] using hbd)
    simpa only [hdx] using hh
  have heU : (a (κ,ξK)).φ=closedDatumExtension (Za ξ).1.1 := by
    change (a (κ,ξK)).φ=closedDatumExtension (Za ξK).1.1
    rw [hZa ξK]
    exact (ha (κ,ξK)).1
  have heV : (a (κ,ξK)).ψ=closedDatumExtension (Za ξ).1.2 := by
    change (a (κ,ξK)).ψ=closedDatumExtension (Za ξK).1.2
    rw [hZa ξK]
    exact (ha (κ,ξK)).2.1
  apply actual_correction_circle_operator_bound hΩ hρ ξ (hinside ξ hξ) (hsep ξ hξ)
    Za (hZaAt ξ hξ)
    (by rw [←heU]; exact (a (κ,ξK)).hφ.mono subset_closure)
    (by rw [←heV]; exact (a (κ,ξK)).hψ.mono subset_closure)
    ζ hone hcut (show 0≤Cbound*p*ε by dsimp [ε]; positivity) hcoord j θ
    (movingParameterDerivative F (ξ,θ)) (hdF ξ hξ θ)
  intro i k
  let ν:=configurationCoordinateDirection i k
  let x:=ξ j+(3*ρ) • circleNormal θ
  have hx : x∈Ω := hinside ξ hξ j (by
    simp only [x,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
    linarith)
  have hX : HasDerivAt (fun t:ℝ => x+t • ν j) (ν j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (ν j)).const_add x
  have hh := hMixed ξK ν (fun t:ℝ => x+t • ν j) (ν j) hX (by simpa using hx)
  simpa only [zero_smul,add_zero] using hh

end RadialPower.TransportCorrection
