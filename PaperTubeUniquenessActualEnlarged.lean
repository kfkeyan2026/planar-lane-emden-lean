import TubeUniquenessArchonEnlargedBall
import TubeUniquenessWeightedBall
import PaperNonlinearActualInverseMap
import PaperNonlinearClosedBackground
import PaperReducedActualCorrectionExteriorSupply

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem closed_pair_eq_of_closed_extension_eq {Ω : Set E}
    (z v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hU : EqOn (closedDatumExtension z.1) (closedDatumExtension v.1) (closure Ω))
    (hV : EqOn (closedDatumExtension z.2) (closedDatumExtension v.2) (closure Ω)) : z=v := by
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    simpa only [closedDatumExtension_apply _ x x.property] using hU x.property
  · apply BoundedContinuousFunction.ext
    intro x
    simpa only [closedDatumExtension_apply _ x x.property] using hV x.property

/-- Every fixed enlarged exponential ball has genuine uniqueness for the
actual nonlinear projected equation. The inverse, its weighted estimate,
the actual nonlinear remainder estimate, and both fixed-point identities
are derived internally. The given constructed correction is not replaced. -/
theorem actual_background_enlarged_nonlinear_uniqueness {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0  ≤  H) (hCg : 0  ≤  Cg) (hCr : 0  ≤  Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ξ∈K,∀i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η  ≤  m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (hM : 0 < M) :
    ∃P : ℝ,0 < P ∧
    ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
    ∀a : ActualNonlinearCorrection d χ η Ccorr,
    ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2 → ℝ,
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      (let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq
          d.closedV d.closedU z;
        d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
          (closedDatumExtension z.1) (closedDatumExtension z.2) c) →
      z=a.closedPair ∧ c=a.c := by
  obtain ⟨PL,CL,hPL,hCL,hInv⟩ := actual_closed_inverse_weighted_bound
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1
    (by linarith : η < m-2) hχb hχ hnear hcut
  obtain ⟨PN,CN,_hPN,hCN,hNon⟩ := actual_nonlinear_remainder_bounds (C₀:=1)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hm.le hρ hH hCg hCr (by norm_num) hK hinside
  let M₀ := max M Ccorr
  have hM₀ : 0 < M₀ := hM.trans_le (le_max_left _ _)
  obtain ⟨PU,_hPU,hUnique⟩ := uniform_closed_weighted_enlarged_uniqueness
    (C₀:=1) hk₀ hk hη hM₀ (by norm_num) hCL.le hCN.le
  refine ⟨max PL (max PN PU),hPL.trans_le (le_max_left _ _),?_⟩
  intro d hp a z c hz hsol
  have hpL : PL ≤ d.p := (le_max_left _ _).trans hp
  have hpN : PN ≤ d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpU : PU ≤ d.p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨S,L,_hLdef,hSol⟩ := hInv d hpL
  let w := residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  have hNL : NonlinearRemainderEstimates Ω w (closedDatumExtension d.closedV)
      (closedDatumExtension d.closedU) d.p (d.κ*d.p) CN 1 :=
    d.nonlinear_closed_estimates (hNon d hpN).2.2
  have hL : ∀f,‖L f‖ ≤ CL*d.p*pairWeightedSize w f :=
    fun f=>(hSol f).2.2.2.2.2.2.1
  let force := fun v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ) =>
    -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU v
  have identify (v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (b : Fin N×Fin 2 → ℝ)
      (hs : d.Solution χ (closedDatumExtension (force v).1) (closedDatumExtension (force v).2)
        (closedDatumExtension v.1) (closedDatumExtension v.2) b) :
      L (force v)=v ∧ (S (force v)).2=b := by
    obtain ⟨_hsol,_hu,_hv,_hu0,_hv0,_hsize,_hnorm,_hc,huniq⟩ := hSol (force v)
    obtain ⟨hU,hV,hb⟩ := huniq (closedDatumExtension v.1) (closedDatumExtension v.2) b hs
    exact ⟨(closed_pair_eq_of_closed_extension_eq v (L (force v)) hU hV).symm,hb.symm⟩
  obtain ⟨hzfix,hzc⟩ := identify z c hsol
  obtain ⟨hafix,hac⟩ := identify a.closedPair a.c a.closedPair_solution
  have he : 0  ≤  (Real.exp (-(d.p*concentrationRate d.κ)))^η :=
    Real.rpow_nonneg (Real.exp_pos _).le _
  have hzM : ‖z‖ ≤ M₀*(Real.exp (-(d.p*concentrationRate d.κ)))^η :=
    hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  have haM : ‖a.closedPair‖ ≤ M₀*(Real.exp (-(d.p*concentrationRate d.κ)))^η :=
    a.closedPair_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  have heq : z=a.closedPair :=
    (hUnique d.p d.κ hpU d.hκ d.hp d.hq).2 Ω hb w d.closedV d.closedU hNL L
      d.closedResidual z a.closedPair hL hzM haM hzfix hafix
  refine ⟨heq,?_⟩
  rw [heq] at hzc
  exact hzc.symm.trans hac

end PlanarArxiv.Construction
