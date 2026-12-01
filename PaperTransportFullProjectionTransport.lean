import PaperTransportCanonicalProjectionGlobal
import PaperTransportCanonicalHarmonicRemainder
import TransportBranchGerm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual global projected sum has the original O(1/p) transport
bound. Harmonic differentiability and its quantitative bound are proved
internally from the literal traces on the same matching branch. -/
theorem actual_full_global_projection_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
    {K : Set (Fin n → Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ∈K, ∀ i, ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K, ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ : ℝ→ℝ} (hζabs : ∀ r≥0, |ζ r|≤1)
    (hζone : ∀ r, 0≤r → r≤13*ρ/4 → ζ r=1)
    (hζcut : ∀ r, 7*ρ/2≤r → ζ r=0) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n → Plane) → Fin n → ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U, ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ ξ∈K, ∀ v : Fin n → Plane, ‖v‖≤1 →
        ∀ RU RV : ℝ → Fin n → Plane → ℝ,
        (∀ j, ∀ᶠ t in 𝓝 (0:ℝ),
          ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
          HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
          EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
          EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
        ∀ x∈Ω,
          let W := configurationTransportVelocity ζ ξ v x
          let pu := fun t : ℝ => ∑j, matchedProjectionU hΩ hb hgraph p κ hp hq
            (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W)
          let pv := fun t : ℝ => ∑j, matchedProjectionV hΩ hb hgraph p κ hp hq
            (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W)
          HasDerivAt pu (deriv pu 0) 0 ∧ HasDerivAt pv (deriv pv 0) 0 ∧
            |deriv pu 0|+|deriv pv 0|≤C/p := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i => hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  obtain ⟨Ug,Pg,Cg,hUg,hKUg,hUgc,hPg,hCg,hglobal⟩ :=
    actual_canonical_global_projection_from_harmonic hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hK hρ hinside hsep hζabs hζone hζcut
  obtain ⟨Ur,Pr,Cr,hUr,hKUr,_hUrc,_hPr,hCr,hrem⟩ :=
    actual_canonical_harmonic_remainder_transport_bound (B:=(n:ℝ)) hΩ hb hgraph hJ hk₀ hk hm
      (show 0<4*ρ by positivity) (by positivity) hK hsub hinside
  refine ⟨Ug∩Ur,max Pg Pr,Cg*(1+Cr),hUg.inter hUr,
    fun ξ hξ => ⟨hKUg hξ,hKUr hξ⟩,(closure_mono inter_subset_left).trans hUgc,
    hPg.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp,hq,z,hzOn,hz,hproj⟩ := hglobal p κ ((le_max_left _ _).trans hpP) hκ
  obtain ⟨_hp,_hq,zr,_hzrOn,hzr,hr⟩ := hrem p κ ((le_max_right _ _).trans hpP) hκ
  refine ⟨hp,hq,z,hzOn.mono inter_subset_left,fun ξ hξ => hz ξ hξ.1,?_⟩
  intro ξ hξ v hv RU RV hR x hx
  let W := configurationTransportVelocity ζ ξ v x
  have hW : ‖W‖≤(n:ℝ) := configurationTransportVelocity_norm_le hζabs ξ v hv x
  have hez : z =ᶠ[𝓝 ξ] zr := matching_branch_eventuallyEq hUg hUr
    (fun η hη => (hz η hη).2.2.2)
    (fun η hη => ⟨(hzr η hη).2.1,(hzr η hη).2.2.1.le⟩) (hKUg hξ) (hKUr hξ)
  have ht : Tendsto (fun t : ℝ => ξ+t • v) (𝓝 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℝ => ξ+t • v) := by fun_prop
    simpa only [zero_smul,add_zero] using hc.continuousAt.tendsto (x:=(0:ℝ))
  have hrr (j : Fin n) := hr ξ hξ j v hv (fun t => RU t j) (fun t => RV t j) (by
    filter_upwards [hR j,hez.comp_tendsto ht] with t hrt he
    dsimp only [Function.comp_apply] at he
    rw [← he]
    exact hrt) x hx W hW
  have hrate : 0≤concentrationRate κ := by
    unfold concentrationRate
    have hκ0 := hk₀.trans_le hκ.1
    positivity
  have he1 : Real.exp (-(p*concentrationRate κ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [hp])
  have hepow : (Real.exp (-(p*concentrationRate κ)))^(m-2)≤1 :=
    Real.rpow_le_one (Real.exp_pos _).le he1 (by linarith)
  exact hproj ξ hξ v hv x hx RU RV Cr hCr.le
    (fun j => (hrr j).1) (fun j => (hrr j).2.1) (fun j =>
      (hrr j).2.2.trans (div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hepow hCr.le]) (by linarith)))

end PlanarArxiv.Construction
