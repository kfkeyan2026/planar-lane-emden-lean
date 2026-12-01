import ReducedCanonicalCoefficientMovingJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalMatchingJetBounds
import ReducedActualOuterCoefficientC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Canonical matching uniqueness supplies all value and velocity inputs
to the actual normalized coefficient estimate. -/
theorem uniform_canonical_coefficient_moving_jet {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→Plane)→Fin N→ℝ×ℝ,∀ξ∈K,DifferentiableAt ℝ z ξ→
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0)→
    ∀v:Fin N→Plane,‖v‖≤1→∀j:Fin N,
    let Z:=fun t:ℝ=>z (ξ+t • v)
    let AU:=fun t=>p*(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(Z t j).1)*
      massA (matchedProfile p κ (Z t j).2 hp hq)/(κ*p))
    let AV:=fun t=>p*(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(Z t j).1)*
      massB (matchedProfile p κ (Z t j).2 hp hq)/p)
    HasDerivAt AU (deriv AU 0) 0 ∧ HasDerivAt AV (deriv AV 0) 0 ∧
    |AU 0-canonicalOuterCoefficientU κ|+|deriv AU 0|+
      |AV 0-canonicalOuterCoefficientV κ|+|deriv AV 0|≤C*(1+Real.log p)/p := by
  obtain ⟨P₀,E,M,V,hP₀,hE,hM,_hV,hbounds⟩:=uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₁,C,hP₁,hC,hcoeff⟩:=uniform_actual_outer_coefficient_C1 hJ hk₀ hk hE.le hM.le
  refine ⟨max P₀ P₁,2*C,hP₁.trans_le (le_max_right _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear v hv j Z AU AV
  obtain ⟨hz0,hzD,_⟩:=hbounds p κ ((le_max_left _ _).trans hpP) hκ z ξ hξ hnear
  have hline:HasDerivAt (fun t:ℝ=>ξ+t • v) v 0:=by
    convert! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ using 1; simp only [one_smul]
  have hZ:HasDerivAt Z (fderiv ℝ z ξ v) 0:=by
    have hzBase:HasFDerivAt z (fderiv ℝ z ξ) ((fun t:ℝ=>ξ+t • v) 0):=by simpa using hz.hasFDerivAt
    exact hzBase.comp_hasDerivAt 0 hline
  have hZD:‖deriv Z 0‖≤M:=by
    rw [hZ.deriv]
    exact ((fderiv ℝ z ξ).le_opNorm v).trans
      ((mul_le_mul hzD hv (norm_nonneg _) hM.le).trans_eq (mul_one M))
  have hZ0:∀j,|(Z 0 j).1|≤E ∧ |(Z 0 j).2|≤E:=by
    intro j
    have hn:‖Z 0 j‖≤E:=by simpa only [Z,zero_smul,add_zero] using (norm_le_pi_norm (z ξ) j).trans hz0
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (Z 0 j)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (Z 0 j)).trans hn⟩
  obtain ⟨hu,hv',hc,hd⟩:=hcoeff p κ ((le_max_right _ _).trans hpP) hκ hp hq N Z
    hZ.differentiableAt hZ0 hZD j
  refine ⟨hu,hv',?_⟩
  have hlog:=Real.log_nonneg hp.le
  have hrate:C/p≤C*(1+Real.log p)/p:=div_le_div_of_nonneg_right (by nlinarith) (zero_lt_one.trans hp).le
  change |AU 0-canonicalOuterCoefficientU κ|+|AV 0-canonicalOuterCoefficientV κ|≤C*(1+Real.log p)/p at hc
  change |deriv AU 0|+|deriv AV 0|≤C/p at hd
  have hsum:=add_le_add hc (hd.trans hrate)
  calc
    _ ≤ C*(1+Real.log p)/p+C*(1+Real.log p)/p := by linarith only [hsum]
    _ = _ := by ring

end PlanarArxiv.Construction




