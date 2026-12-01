import TubeModulationActualConclusion
import UniqueReducedZeroOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TubeModulation
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Literal center modulation for the very same approximate background
family selected near the original nondegenerate critical configuration.
The compact subset is fixed before the modulation threshold and constants.
The uniqueness ball has positive radius even when the discrepancy is zero. -/
def OriginalTubeModulationFamilySupply {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → E) : Prop :=
  ∃R ρ : ℝ,∃χ : ℝ → ℝ,∃H Cg P₀ Ccorr Cforce : ℝ,
    0 < R ∧ 0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
    closedBall ξstar R⊆admissibleConfigurations N Ω ∧
    ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0 : ℝ) 1) ∧
    (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
    (∀ξ∈closedBall ξstar R,∀i j,i≠j →
      Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃A : (p : ℝ) → P₀≤p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg
      m η Ccorr Cforce p χ (closedBall ξstar R),
      (∀p hp,∀κ : Icc k₀ k₁,∃!ξ : ball ξstar R,(A p hp).ambientForce κ ξ=0) ∧
      ∀K₀ : Set (Fin N → E),IsCompact K₀ → K₀⊆ball ξstar R →
      ∃P C r₀ r₁ : ℝ,P₀≤P ∧ 0 < P ∧ 0 < C ∧ 0 < r₀ ∧ 0 < r₁ ∧
      ∀p (hp₀ : P₀≤p),P≤p → ∀κ : Icc k₀ k₁,
      ∀ξ₀ : closedBall ξstar R,(ξ₀ : Fin N → E)∈K₀ →
      let d := fun ξ : closedBall ξstar R => (A p hp₀).d (κ,ξ)
      let W := fun ξ : closedBall ξstar R => ((d ξ).closedU,(d ξ).closedV)
      let δ₀ := fun i => Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
      let scaledNorm := fun β : Fin N → E =>
        ‖fun ν : Fin N×Fin 2 => (p*δ₀ ν.1)⁻¹*(β ν.1 ν.2-ξ₀.val ν.1 ν.2)‖
      {β : Fin N → E | scaledNorm β≤r₁/p}∈𝓝 (ξ₀ : Fin N → E) ∧
      {β : Fin N → E | scaledNorm β≤r₁/p}⊆ball ξstar R ∧
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),(‖z.1-(W ξ₀).1‖+‖z.2-(W ξ₀).2‖)≤r₀/p →
      ∃ξ : closedBall ξstar R,(ξ : Fin N → E)∈ball ξstar R ∧
        scaledNorm ξ≤C*(‖z.1-(W ξ₀).1‖+‖z.2-(W ξ₀).2‖) ∧
        scaledNorm ξ≤r₁/p ∧
        (∀i,‖ξ.val i-ξ₀.val i‖≤C*p*δ₀ i*(‖z.1-(W ξ₀).1‖+‖z.2-(W ξ₀).2‖)) ∧
        (‖z.1-(W ξ).1‖+‖z.2-(W ξ).2‖)≤C*(‖z.1-(W ξ₀).1‖+‖z.2-(W ξ₀).2‖) ∧
        (∀μ : Fin N×Fin 2,∫x in Ω,(d ξ).testingWeight χ μ x*
          (closedDatumExtension z.1 x+closedDatumExtension z.2 x-
            (d ξ).sumU x-(d ξ).sumV x)=0) ∧
        ∀β : closedBall ξstar R,scaledNorm β≤r₁/p →
          (∀μ : Fin N×Fin 2,∫x in Ω,(d β).testingWeight χ μ x*
            (closedDatumExtension z.1 x+closedDatumExtension z.2 x-
              (d β).sumU x-(d β).sumV x)=0) → β=ξ

/-- The matching interval is transparent in this intermediate statement;
all actual background, ordinary derivative and matrix data are constructed. -/
theorem original_tube_modulation_with_parameters {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ≤2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    OriginalTubeModulationFamilySupply hΩ hb hg k₀ k₁ m η ξstar := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,_D,hR,hρ,hH,hCg,hP₀,hCc,hCf,_hD,hK,hConv,hsub,
    hχinf,_hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,_hopen,_hballconv,_hstar,hA⟩ :=
    actual_original_unique_reduced_zero_with_parameters hΩ hb hg hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩ := exists_unique_zero_transport_cutoff hρ
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχinf,hχ01,hχone,hχcut,hinside,hsep,A,?_,?_⟩
  · intro p hp κ
    obtain ⟨Ξ,_U,_V,_hΞ,_hΞv,_hUV,_hUVc,hSelected,_hCont⟩ := hA p hp
    exact (hSelected κ).2.2.1
  · intro K₀ hK₀ hK₀ball
    have hK₀int : K₀⊆interior (closedBall ξstar R) := by
      intro ξ hξ
      exact mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (isOpen_ball.mem_nhds (hK₀ball hξ)) ball_subset_closedBall)
    obtain ⟨PM,C,r₀,r₁,_hPM,hC,hr₀,hr₁,hMod⟩ := actual_background_modulation_sum
      (hΩ:=hΩ) (hb:=hb) (hg:=hg) hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hConv hsub hK₀ hK₀int
      hinside hsep hσ hσ2 hη hη1 hηm
      (hχinf.of_le (by norm_num)) hnear hχ01 hχcut hζ.continuous hζabs hone hcut
    refine ⟨max P₀ PM,C,r₀,r₁,le_max_left _ _,hP₀.trans_le (le_max_left _ _),hC,hr₀,hr₁,?_⟩
    intro p hp₀ hp κ ξ₀ hξ₀
    have hpM : PM≤p := (le_max_right _ _).trans hp
    have hresult := hMod p hpM (A p hp₀).d (A p hp₀).hdp (A p hp₀).hdk
      (A p hp₀).hdx (fun t=>((A p hp₀).htube t).le) κ ξ₀ hξ₀
    simpa only [ActualBackgroundModulationSumAt,interior_closedBall ξstar hR.ne',
      Pi.sub_apply,PiLp.sub_apply,sub_sub] using hresult

/-- Original center modulation, with shooting, weight and error exponents
chosen internally from the positive compact kappa interval. -/
theorem original_tube_modulation {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀≤k₁)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η : ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalTubeModulationFamilySupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_tube_modulation_with_parameters hΩ hb hg hJ hk₀ hk hm
    hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end RadialPower.TubeModulation
