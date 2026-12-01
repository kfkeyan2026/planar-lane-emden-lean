import PaperTransportCanonicalResidual
import PaperTransportCanonicalHarmonicRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual canonical Laplacian residual satisfies the original weighted
transport estimate. No harmonic-remainder derivative or quantitative estimate
is assumed: both follow internally from the same original harmonic functions
and their literal finite-tail boundary traces. -/
theorem actual_full_residual_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
    (hσ : 0≤σ) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m - 2 - σ)
    {K : Set (Fin n→Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ : ℝ→ℝ} (hζabs : ∀r≥0,|ζ r|≤1)
    (hζone : ∀r,0≤r → r≤13*ρ/4 → ζ r=1) (hζcut : ∀r,7*ρ/2≤r → ζ r=0) :
    let R:=canonicalRobin hΩ hb hgraph
    let G:=fun x ξ=>canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n→Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n→Plane)→Fin n→ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀y : Fin n→ℝ×ℝ,‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ξ∈K,∀v : Fin n→Plane,‖v‖≤1 →
        ∀RU RV : ℝ→Fin n→Plane→ℝ,
        (∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t)) →
        (∀j,∀ᶠt in 𝓝 (0:ℝ),
          ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
          HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
          EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
          EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
        let W:=fun x=>configurationTransportVelocity ζ ξ v x
        let δ:=fun i=>Real.exp (-(p*concentrationRate κ+(z ξ i).1))
        let w:=residualWeight σ δ ξ
        let f:=fun x=>deriv (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W x)) 0
        let g:=fun x=>deriv (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W x)) 0
        BddAbove ((fun x=>|f x|/w x) '' Ω) ∧ BddAbove ((fun x=>|g x|/w x) '' Ω) ∧
          starGauge Ω w f+starGauge Ω w g≤C*(Real.exp (-(p*concentrationRate κ)))^η/p := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  obtain ⟨Ur,Pr,Cr,hUr,hKUr,_hUrc,_hPr,hCr,hrem⟩:=
    actual_canonical_harmonic_remainder_transport_bound (B:=(n:ℝ)) hΩ hb hgraph hJ hk₀ hk hm
      (show 0<4*ρ by positivity) (by positivity) hK hsub hinside
  obtain ⟨Ug,Pg,Cg,hUg,hKUg,hUgc,hPg,hCg,hres⟩:=
    actual_canonical_residual_transport_from_harmonic hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hη hη1 hηm hCr.le
      hK hρ hinside hsep hζabs hζone hζcut
  refine ⟨Ug∩Ur,max Pg Pr,Cg,hUg.inter hUr,
    fun ξ hξ=>⟨hKUg hξ,hKUr hξ⟩,(closure_mono inter_subset_left).trans hUgc,
    hPg.trans_le (le_max_left _ _),hCg,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp,hq,z,hzOn,hz,hresb⟩:=hres p κ ((le_max_left _ _).trans hpP) hκ
  obtain ⟨_hp,_hq,zr,_hzrOn,hzr,hr⟩:=hrem p κ ((le_max_right _ _).trans hpP) hκ
  refine ⟨hp,hq,z,hzOn.mono inter_subset_left,fun ξ hξ=>hz ξ hξ.1,?_⟩
  intro ξ hξ v hv RU RV hspec hR
  have hez : zr =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUg hUr
    (hKUg hξ) (hKUr hξ) z zr (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzr y hy).2.2.1.le,(hzr y hy).2.1⟩)
  have ht : Tendsto (fun t : ℝ=>ξ+t • v) (𝓝 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℝ=>ξ+t • v):=by fun_prop
    simpa only [zero_smul,add_zero] using hc.continuousAt.tendsto (x:=(0:ℝ))
  have hrr (x : Plane) (hx : x∈Ω) (j : Fin n) :=
    hr ξ hξ j v hv (fun t=>RU t j) (fun t=>RV t j) (by
      filter_upwards [hR j,hez.comp_tendsto ht] with t hrt he
      dsimp only [Function.comp_apply] at he
      rw [he]
      exact hrt) x hx (configurationTransportVelocity ζ ξ v x)
        (configurationTransportVelocity_norm_le hζabs ξ v hv x)
  exact hresb ξ hξ v hv RU RV hspec
    (fun x hx j=>(hrr x hx j).1) (fun x hx j=>(hrr x hx j).2.1)
    (fun x hx j=>(hrr x hx j).2.2)

end PlanarArxiv.Construction
