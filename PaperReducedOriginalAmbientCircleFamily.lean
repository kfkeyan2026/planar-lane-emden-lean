import ReducedOriginalAmbientCircleFamily
import PaperCorrectionDifferentialActualDerivatives
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedOriginalAmbientCorrectionFamily
import PaperReducedActualCorrectionCircleValueBound
import ReducedOriginalCircleCorrectionData
import ReducedCorrectionCircleOperatorBound
import PaperReducedActualCorrectionJointC1
import PaperReducedActualCorrectionMovingGradient
import PaperCorrectionNeighborhoodFamilyC1
import PaperCorrectionOriginalRadiusSupply
import PaperCorrectionActualFamilyParameterPoisson
import PaperTransportOriginalCurveData
import PaperTransportCorrectionPointwiseBounds
import PaperCorrectionConstructDifferentialData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching MatchingGreen LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exposes the actual donor background and correction on the whole geometric
 neighbourhood, together with exact original-radius identities.
 A single original correction family has all Proposition 5.3 transport
bounds and the genuine joint value/gradient regularity required for 5.4.
The donor family is constructed on a real geometric neighbourhood first;
original compact-boundary points retain ambient derivatives and the original
physical radius. All thresholds precede the chosen p and family. -/
theorem original_ambient_correction_circle_family {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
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
    ∃H Cg Hp Cgp P M Ccorr Cbound A:ℝ,
      0 ≤ H ∧ 0 < Cg ∧ 0 ≤ Hp ∧ 0 < Cgp ∧ 0 < P ∧ 0 < M ∧ 0 < Ccorr ∧ 0 < Cbound ∧ 0 < A ∧
      ∀p≥P,
      ∃dp:(Icc k₀ k₁×Kplus)→ActualLinearBackground hΩ hb hgraph k₀ k₁ (15*ρ/16) Hp Cgp Cgp m Kplus,
        (∀t,(dp t).p=p) ∧ (∀t,(dp t).κ=t.1) ∧ (∀t,(dp t).ξ=t.2) ∧
        (∀t,‖(dp t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
      ∃wp:∀t,ActualNonlinearCorrection (dp t) χ η Ccorr,
      ∃d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
        (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
        (∀t,∀β:Kplus,(β:Fin N→E)=t.2 →
          (d t).z=(dp (t.1,β)).z ∧ EqOn (d t).sumU (dp (t.1,β)).sumU (closure Ω) ∧
          EqOn (d t).sumV (dp (t.1,β)).sumV (closure Ω)) ∧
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
          (∀β:Kplus,(wp (κ,β)).φ=closedDatumExtension (Za β).1.1 ∧
            (wp (κ,β)).ψ=closedDatumExtension (Za β).1.2 ∧ (wp (κ,β)).c=(Za β).2) ∧
          (∀ξ:K,∀x∈Ω,(∀j,15*ρ/16 < ‖x-(ξ:Fin N→E) j‖) →
            ContDiffAt ℝ 1 (fun z:(Fin N→E)×E =>
              ((closedDatumExtension (Za z.1).1.1 z.2,closedDatumExtension (Za z.1).1.2 z.2),
               (DeGiorgi.smoothGradField (closedDatumExtension (Za z.1).1.1) z.2,
                DeGiorgi.smoothGradField (closedDatumExtension (Za z.1).1.2) z.2))) ((ξ:Fin N→E),x)) ∧
          ∀j:Fin N,
          let F:(Fin N→E)×ℝ→ForceCircleJet := fun z =>
            actualForceCircleJet (fun ξ:Fin N→E => ξ j) (3*ρ)
              (fun ξ => closedDatumExtension (Za ξ).1.1)
              (fun ξ => closedDatumExtension (Za ξ).1.2) z.1 z.2
          ContDiffOn ℝ 1 F (K×ˢ(univ:Set ℝ)) ∧
            ContinuousOn (movingParameterDerivative F) (K×ˢ(univ:Set ℝ)) ∧
            (∀ξ∈K,∀θ:ℝ,HasFDerivAt (fun β => F (β,θ))
              (movingParameterDerivative F (ξ,θ)) ξ) ∧
            ∀ξ∈K,∀θ:ℝ,
              let ε:=(Real.exp (-(p*concentrationRate κ)))^η
              ‖F (ξ,θ)‖ ≤ A*ε ∧
              ‖movingParameterDerivative F (ξ,θ)‖ ≤ (2*(N:ℝ))*(Cbound*p*ε) ∧
              ‖p • F (ξ,θ)‖+‖p • movingParameterDerivative F (ξ,θ)‖ ≤
                (A+2*(N:ℝ)*Cbound)*p^2*ε := by
  classical
  intro Kplus
  obtain ⟨H,Cg,Hp,Cgp,P,M,Ccorr,Cbound,hH,hCg,hHp,hCgp,hP,hM,hCcorr,hCbound,hFamily⟩ :=
    original_ambient_correction_transport_family hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  obtain ⟨Pv,A,hPv,hA,hSize⟩ := actual_correction_circle_value_gradient_bound
    (Cg:=Cg) (Cr:=Cg) (C₀:=Ccorr) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le
    hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hCcorr
  refine ⟨H,Cg,Hp,Cgp,max P (max Pv 1),M,Ccorr,Cbound,A,hH,hCg,hHp,hCgp,
    hP.trans_le (le_max_left _ _),hM,hCcorr,hCbound,hA,?_⟩
  intro p hp
  have hpP : P≤p := (le_max_left _ _).trans hp
  have hpV : Pv≤p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hp1 : 1≤p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hp0 : 0<p := hP.trans_le hpP
  obtain ⟨dp,hdpp,hdkp,hdxp,htubep,wp,d,hdp,hdk,hdx,htube,hident,z,c,hz,hc,hsmall,a,ha,hAmbient⟩ := hFamily p hpP
  refine ⟨dp,hdpp,hdkp,hdxp,htubep,wp,d,hdp,hdk,hdx,htube,hident,z,c,hz,hc,hsmall,a,ha,?_⟩
  intro κ
  obtain ⟨Za,hZa,hZaC,hZaAt,hwpZa,hJoint,hMixed,hData⟩ := hAmbient κ
  refine ⟨Za,hZa,hZaC,hZaAt,hwpZa,hJoint,?_⟩
  intro j F
  obtain ⟨hF,hDF,hdF⟩ := original_circle_correction_parameter_jets hρ hinside hsep Za
    (fun ξ hξ => hJoint ⟨ξ,hξ⟩) j
  refine ⟨hF,hDF,hdF,?_⟩
  intro ξ hξ θ ε
  let ξK : K := ⟨ξ,hξ⟩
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
  have hVal : ‖F (ξ,θ)‖ ≤ A*ε := by
    have hh := hSize (d (κ,ξK)) (by simpa only [hdp] using hpV) (a (κ,ξK)) j θ
    simpa only [F,actualForceCircleJet,hdx,hdp,hdk,heU,heV] using hh
  have hOp : ‖movingParameterDerivative F (ξ,θ)‖ ≤ (2*(N:ℝ))*(Cbound*p*ε) := by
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
  refine ⟨hVal,hOp,?_⟩
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hp0]
  calc
    p*‖F (ξ,θ)‖+p*‖movingParameterDerivative F (ξ,θ)‖ ≤
        p*(A*ε)+p*((2*(N:ℝ))*(Cbound*p*ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left hVal hp0.le) (mul_le_mul_of_nonneg_left hOp hp0.le)
    _ ≤ (A+2*(N:ℝ)*Cbound)*p^2*ε := by
      have he : 0≤ε := by dsimp [ε]; positivity
      have hsq : p≤p^2 := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hsq (show 0≤A*ε by positivity)
      nlinarith only [hh]

end PlanarArxiv.Construction
