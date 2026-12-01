import ReducedActualBackgroundCurveErrorIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalBackgroundForceErrorIntegrated
import PaperReducedProjectionSpecIdentity
import PaperTransportProjectionFamilySupply

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionCell LinearInverse ReducedC1
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual given projection family inherits the normalized circle
error from genuine harmonic representatives by Dirichlet uniqueness on
the whole closed domain and a real parameter/spatial circle germ. The
given representatives need no assumed harmonic-tail trace. -/
theorem actual_background_force_curve_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,DifferentiableAt ℝ z ξ→
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0)→
    ∀RU RV:(Fin N→E)→Fin N→E→ℝ,
    (∀ᶠβ in 𝓝 ξ,ActualProjectionSpec hΩ hb hgraph p κ hp hq β (z β) (RU β) (RV β))→
    ∀v:Fin N→E,‖v‖≤1→∀i:Fin N,∀θ:ℝ,
    let B:=actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ)
      (fun β y=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq β (z β) (RU β) j y)
      (fun β y=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq β (z β) (RV β) j y)
    let L:=actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ)
      (fun β y=>canonicalOuterCoefficientU κ*canonicalGreenSum hΩ hb hgraph β y)
      (fun β y=>canonicalOuterCoefficientV κ*canonicalGreenSum hΩ hb hgraph β y)
    let H:=fun t:ℝ=>p • B (ξ+t • v) θ-L (ξ+t • v) θ
    HasDerivAt H (deriv H 0) 0 ∧ ‖H 0‖+‖deriv H 0‖≤
      C*((1+Real.log p)/p+(Real.exp (-(p*concentrationRate κ)))^(m-2)) := by
  classical
  obtain ⟨P,C,hP,hC,herror⟩ := uniform_canonical_background_force_jet_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep
  refine ⟨max P (max 3 (3/k₀)),C,hP.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear RU RV hspec v hv i θ B L H
  have hp0:0<p := zero_lt_one.trans hp
  have hpP₀:P≤p := (le_max_left _ _).trans hpP
  have hp3:3≤p := ((le_max_left _ _).trans (le_max_right _ _)).trans hpP
  have hpk:3/k₀≤p := ((le_max_right _ _).trans (le_max_right _ _)).trans hpP
  have hkp:3≤k₀*p := by
    have hh := mul_le_mul_of_nonneg_left hpk hk₀.le
    rw [mul_div_cancel₀ _ hk₀.ne'] at hh
    exact hh
  have hq2:2<κ*p := lt_of_lt_of_le (by linarith : 2<k₀*p)
    (mul_le_mul_of_nonneg_right hκ.1 hp0.le)
  obtain ⟨SU,SV,hactual⟩ := actual_projection_family_exists hΩ hb hgraph hholder hα₀ hα₀1 p κ hp hq
    (by linarith) hq2 z
  let path:=fun t:ℝ=>ξ+t • v
  have ht:Tendsto path (𝓝 (0:ℝ)) (𝓝 ξ) := by
    have hh:Continuous path := by dsimp [path]; fun_prop
    simpa only [path,zero_smul,add_zero] using hh.continuousAt.tendsto (x:=(0:ℝ))
  have hR:∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (path t) (z (path t)) (RU (path t)) (RV (path t)) := ht.eventually hspec
  have hS:=actual_projection_family_along_curve hΩ hb hgraph p κ hp hq z SU SV hactual ξ v (hsub hξ).1
  have hsp:∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (path t) (z (path t)) (SU (path t)) (SV (path t)) := hS.mono (fun _ hh=>hh.1)
  have htrace j:∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (SU (path t) j) (closure Ω) ∧
      ContinuousOn (SV (path t) j) (closure Ω) ∧
      HarmonicOnNhd (SU (path t) j) Ω ∧ HarmonicOnNhd (SV (path t) j) Ω ∧
      EqOn (SU (path t) j) (physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
        (z (path t) j).1 (path t j)) (frontier Ω) ∧
      EqOn (SV (path t) j) (physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
        (z (path t) j).1 (path t j)) (frontier Ω) := by
    filter_upwards [hS] with t ht
    exact ⟨(ht.2 j).1.continuousOn,(ht.2 j).2.1.continuousOn,(ht.2 j).2.2⟩
  let Bs:=actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ)
    (fun β y=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq β (z β) (SU β) j y)
    (fun β y=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq β (z β) (SV β) j y)
  let Hs:=fun t:ℝ=>p • Bs (path t) θ-L (path t) θ
  have herr:HasDerivAt Hs (deriv Hs 0) 0 ∧ ‖Hs 0‖+‖deriv Hs 0‖≤
      C*((1+Real.log p)/p+(Real.exp (-(p*concentrationRate κ)))^(m-2)) :=
    herror p κ hpP₀ hκ hp hq z ξ hξ hz hnear v hv
      (fun t=>SU (path t)) (fun t=>SV (path t)) hsp htrace i θ
  have hx0:ξ i+(3*ρ) • circleNormal θ∈Ω := by
    apply hinside ξ hξ i
    simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
    linarith
  have hx:∀ᶠt in 𝓝 (0:ℝ),path t i+(3*ρ) • circleNormal θ∈Ω := by
    have hh:Continuous (fun t:ℝ=>path t i+(3*ρ) • circleNormal θ) := by dsimp [path]; fun_prop
    have hn:=hh.continuousAt.tendsto.eventually (hΩ.mem_nhds (show path 0 i+(3*ρ) • circleNormal θ∈Ω by simpa [path] using hx0))
    exact hn
  have he:H=ᶠ[𝓝 (0:ℝ)]Hs := by
    filter_upwards [hR,hsp,hx] with t hRt hSt hxt
    obtain ⟨heU,heV⟩ := actual_projection_spec_sum_identity hΩ hb hgraph hp hq
      (path t) (z (path t)) (RU (path t)) (RV (path t)) (SU (path t)) (SV (path t)) hRt hSt
    have heB:B (path t) θ=Bs (path t) θ := actualForceCircleJet_eq_of_open_eq hΩ
      (fun β:Fin N→E=>β i) (3*ρ) _ _ _ _ (path t) θ
      (heU.mono subset_closure) (heV.mono subset_closure) hxt
    change p • B (path t) θ-L (path t) θ=p • Bs (path t) θ-L (path t) θ
    rw [heB]
  have hd:=herr.1.congr_of_eventuallyEq he
  refine ⟨?_,?_⟩
  · rw [he.deriv_eq]
    exact hd
  · rw [he.eq_of_nhds,he.deriv_eq]
    exact herr.2

end PlanarArxiv.Construction
