import ConstructedNondegenerateMomentUniform
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateMomentBound
import PaperTransportCorrectionPointwiseBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate RadialPower.TransportCorrection RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial Matching
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The normalized tangent moment differs from minus the actual translation
Gram by O(1/p). Both transport estimates and concentration decay are supplied
internally; no moment or tangent estimate is a hypothesis. -/
theorem actual_tangent_moment_uniform_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc Cd:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm : 2+σ  <  m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N → E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0  ≤  s  →  s  ≤  ρ  →  χ s=1) (hχcut:∀s,2*ρ ≤ s → χ s=0)
    (hM:0 < M) (hCc:0 ≤ Cc) (hCd:0 ≤ Cd)
    (hζ:ContDiff ℝ ∞ ζ) (hone:∀s,0  ≤  s  →  s  ≤  13*ρ/4  →  ζ s=1)
    (hcut:∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P Cb:ℝ,0 < P ∧0 < Cb ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p → 
      ∀Ca:ℝ,∀a:ActualNonlinearCorrection d χ η Ca,∀i:Fin N,∀k:Fin 2,
      ∀D:ActualTransportDifferentialData d χ a i k,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      ‖D.w 0‖ ≤ M*ε  →  (∑j,|a.c j|) ≤ Cc*ε/d.p  → 
      TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
        (configurationCoordinateDirection i k) χ m σ η Cd  → 
      ∀j:Fin N,∀h:Fin 2,
      |(d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)))*
        actualTangentMoment d χ (dataTangentU D) (dataTangentV D) j h+
        (if i=j then actualNonlinearTranslationGram d χ a j h k else 0)| ≤ Cb/d.p := by
  obtain ⟨P,Ct,hP,hCt,hT⟩:=actual_correction_transport_pointwise_bounds
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hχone hχcut hM hCc hCd hζ hone hcut
  let lam0:ℝ:=k₀/(2*(1+k₁))
  have hlam0:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let S:ℝ:=Real.exp H/lam0
  let A:ℝ:=(1/(lam0*(η/2)))^2
  have hS:0 ≤ S:=by dsimp [S]; positivity
  have hA:0 ≤ A:=sq_nonneg _
  let Cb:ℝ:=testingMass*S*(Cd+Ct*A)+1
  have hCb:0 < Cb:=by dsimp [Cb]; positivity [testingMass_nonneg]
  refine ⟨P,Cb,hP,hCb,?_⟩
  intro d hp Ca a i k D ε hw hc hd j h
  have ht:=(hT d hp Ca a i k D hw hc hd).2.2.1
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have he:0 ≤ ε:=Real.rpow_nonneg (Real.exp_pos _).le _
  have hmom:=actual_data_tangent_moment_bound D hρ hχ.continuous hζ.continuous hχb
    (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) hχcut hone hcut hCd
    (show 0 ≤ Ct*d.p*ε from by positivity) hd ht j h
  have hlam:lam0 ≤ concentrationRate d.κ:=(concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have hs:=shifted_concentration_scale_reciprocal hp0 hlam0 hlam (d.hz j).1
  change Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)) ≤ S/d.p at hs
  have hps:d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)) ≤ S:=by
    have hh:=(le_div_iff₀ hp0).mp hs
    simpa only [mul_comm] using hh
  have hpe:=scaled_exponential_power_reciprocal hp0 hlam0 hlam hη
  change d.p*ε ≤ A/d.p at hpe
  have hinner:Cd/d.p+Ct*d.p*ε ≤ (Cd+Ct*A)/d.p:=by
    calc
      _ = Cd/d.p+Ct*(d.p*ε):=by ring
      _  ≤  Cd/d.p+Ct*(A/d.p):=add_le_add le_rfl (mul_le_mul_of_nonneg_left hpe hCt.le)
      _ = _:=by ring
  exact hmom.trans (calc
    _  ≤  S*(testingMass*((Cd+Ct*A)/d.p)):=
      mul_le_mul hps (mul_le_mul_of_nonneg_left hinner testingMass_nonneg)
        (mul_nonneg testingMass_nonneg (add_nonneg (div_nonneg hCd hp0.le) (by positivity))) hS
    _  ≤  Cb/d.p:=by
      dsimp only [Cb]
      have ht0:=testingMass_nonneg
      field_simp
      nlinarith)

end PlanarArxiv.Construction
