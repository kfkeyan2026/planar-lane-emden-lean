import TransportCorrectionPointwiseBounds
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportCorrectionForcingIdentification
import PaperCorrectionQuantitativeTransportBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Common constants precede the actual background and its parameter curve.
All transported equations, retained moments and forcing bounds are derived
from the genuine ordinary derivatives and the same Lemma 4.2 family. -/
theorem actual_correction_transport_pointwise_bounds {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc Cd : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hCd : 0 ≤ Cd)
    (hζ : ContDiff ℝ ∞ ζ) (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1)
    (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀Ca:ℝ,∀a:ActualNonlinearCorrection d χ η Ca,∀i:Fin N,∀k:Fin 2,
      ∀D:ActualTransportDifferentialData d χ a i k,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      ‖D.w 0‖ ≤ M*ε → (∑j,|a.c j|) ≤ Cc*ε/d.p →
      TransportData.Estimates hΩ hb hgraph d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
        (configurationCoordinateDirection i k) χ m σ η Cd →
      starGauge Ω (fun _ => 1) (D.transportedU ζ)+starGauge Ω (fun _ => 1) (D.transportedV ζ) ≤ C*d.p*ε ∧
      (∑j,|D.dc j|) ≤ C*ε ∧
      (∀x∈Ω,|D.transportedU ζ x|+|D.transportedV ζ x| ≤ C*d.p*ε) ∧
      ∀j:Fin N,∀x:E,|‖x-d.ξ j‖-3*ρ| < ρ/8 →
        ContDiffAt ℝ 1 (D.transportedU ζ) x ∧ ContDiffAt ℝ 1 (D.transportedV ζ) x ∧
          |D.transportedU ζ x|+‖fderiv ℝ (D.transportedU ζ) x‖+
          |D.transportedV ζ x|+‖fderiv ℝ (D.transportedV ζ) x‖ ≤ C*d.p*ε := by
  have hζ2 : ContDiff ℝ 2 ζ := hζ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  obtain ⟨PF,CF,hPF,hCF,hForce⟩ := actual_nonlinear_transport_forcing_family_bound
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hM hCc hCd hζ2 hone hcut
  let CM := (Fintype.card (Fin N×Fin 2):ℝ)*(2*Cd*M)
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  obtain ⟨PQ,CQ,hPQ,hCQ,hQuant⟩ := actual_transport_quantitative_bounds
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1
    (by linarith) hM hCc hCF.le hCM hχb hχ hnear hχone (fun s hs => hχcut s (by linarith))
  refine ⟨max PF PQ,CQ,hPF.trans_le (le_max_left _ _),hCQ,?_⟩
  intro d hp Ca a i k D ε hw hc hdata
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨hu,hv,hHU,hHV,hs⟩ := actual_coordinate_transport_sharp_solution D hρ
    (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) hχ1 hnear hχcut hζ hone hcut
  have hbase := differential_data_base_solution D
  have hforce := hForce d ((le_max_left _ _).trans hp) (D.w 0) a.c hbase hw hc i k
    D.Z D.RU D.RV D.hZ (by simpa only [configurationCoordinateDirection,EuclideanSpace.basisFun_apply] using hdata)
  have heq := differential_data_forcing_identity D ζ hχ1 hnear
  have hforcing : d.forcingSize σ (D.forcingU ζ) (D.forcingV ζ) ≤ CF*ε := by
    change starGauge Ω _ (D.forcingU ζ)+starGauge Ω _ (D.forcingV ζ) ≤ CF*ε
    rw [starGauge_eq_of_eqOn heq.1,starGauge_eq_of_eqOn heq.2]
    simpa only [configurationCoordinateDirection,EuclideanSpace.basisFun_apply] using hforce.2.2
  have hmom := (actual_retained_testing_moments_bound hΩ hb hgraph d.p d.κ d.hp d.hq
    D.Z D.RU D.RV ζ d.ξ (configurationCoordinateDirection i k) hdata (D.w 0)).2
  have hr : (∑j,|D.moments ζ j|) ≤ CM*ε := by
    apply hmom.trans
    calc
      _ ≤ (Fintype.card (Fin N×Fin 2):ℝ)*(2*Cd*(M*ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
      _ = CM*ε := by dsimp [CM]; ring
  exact hQuant d ((le_max_right _ _).trans hp) (D.w 0) a.c hw hc
    (D.forcingU ζ) (D.forcingV ζ) (D.transportedU ζ) (D.transportedV ζ) hHU hHV hu hv
    D.dc (D.moments ζ) hs hforcing hr

end PlanarArxiv.Construction
