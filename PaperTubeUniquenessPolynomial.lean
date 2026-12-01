import PaperTubeUniquenessActualEnlarged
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

/-- The actual projected nonlinear equation is unique on a fixed multiple
of the manuscript polynomial radius p⁻². The weighted inverse and the
quadratic remainder give contraction directly on this ball; the already
chosen exponentially small correction lies in it for all large p. -/
theorem actual_background_polynomial_nonlinear_uniqueness {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0  ≤  H) (hCg : 0  ≤  Cg) (hCr : 0  ≤  Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ξ∈K,∀i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η  ≤  m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    :
    ∃P cstar : ℝ,0 < P ∧ 0 < cstar ∧
    ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
    ∀a : ActualNonlinearCorrection d χ η Ccorr,
    ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2 → ℝ,
      ‖z‖ ≤ cstar/d.p^2 →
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
  let cstar : ℝ := 1/(8*CL*CN+1)
  have hden : 0 < 8*CL*CN+1 := by positivity
  have hcstar : 0 < cstar := by dsimp only [cstar]; positivity
  have hcsmall : 4*CL*CN*cstar < 1 := by
    dsimp only [cstar]
    rw [mul_one_div]
    apply (div_lt_one hden).mpr
    nlinarith [mul_pos hCL hCN]
  let MC : ℝ := max 1 Ccorr
  have hMC : 0 < MC := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨PS,_hPS,hSmall⟩ := actual_concentration_contraction_threshold
    (M:=1) (D:=2*MC/cstar) (C₀:=1) hk₀ hk hη (by norm_num)
    (by positivity) (by norm_num)
  refine ⟨max PL (max PN (max PS (2*cstar))),cstar,
    hPL.trans_le (le_max_left _ _),hcstar,?_⟩
  intro d hp a z c hz hsol
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  have hp2 : 0 < d.p^2 := sq_pos_of_pos hp0
  have hpL : PL ≤ d.p := (le_max_left _ _).trans hp
  have hpN : PN ≤ d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpS : PS ≤ d.p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpC : 2*cstar ≤ d.p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hrad : 2*(cstar/d.p^2) ≤ 1/d.p := by
    apply (le_div_iff₀ hp0).mpr
    apply (le_of_mul_le_mul_right ?_ hp0)
    have he : (2*(cstar/d.p^2)*d.p)*d.p=2*cstar := by field_simp [hp0.ne']
    rw [he,one_mul]
    exact hpC
  have haBall : ‖a.closedPair‖ ≤ cstar/d.p^2 := by
    have hs := (hSmall d.p d.κ hpS d.hκ).2.2
    have hs' := mul_le_mul_of_nonneg_left hs hcstar.le
    have he : cstar*((2*MC/cstar)*d.p^2*
        (Real.exp (-(d.p*concentrationRate d.κ)))^η)=
        2*MC*d.p^2*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
      field_simp [hcstar.ne']
    rw [he] at hs'
    apply a.closedPair_norm.trans
    apply (le_div_iff₀ hp2).mpr
    have hcc : Ccorr ≤ MC := le_max_right _ _
    have hb := mul_le_mul_of_nonneg_right hcc
      (mul_nonneg (Real.rpow_nonneg (Real.exp_pos (-(d.p*concentrationRate d.κ))).le η) hp2.le)
    nlinarith [hb]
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
  have hsmall : 4*CL*CN*d.p^2*(cstar/d.p^2) < 1 := by
    have he : 4*CL*CN*d.p^2*(cstar/d.p^2)=4*CL*CN*cstar := by field_simp [hp0.ne']
    rw [he]
    exact hcsmall
  have heq : z=a.closedPair := closed_weighted_nonlinear_unique_in_ball hb
    d.hp d.hq hCL.le hCN.le (div_pos hcstar hp2) hrad d.closedV d.closedU hNL L
    d.closedResidual z a.closedPair hL hsmall hz haBall hzfix hafix
  refine ⟨heq,?_⟩
  rw [heq] at hzc
  exact hzc.symm.trans hac

end PlanarArxiv.Construction
