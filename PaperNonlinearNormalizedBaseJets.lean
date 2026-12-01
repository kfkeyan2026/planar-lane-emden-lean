import PaperNonlinearNormalizedErrorJets
import NonlinearProfileIteratedJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original normalized projected backgrounds have actual uniform first
and second derivatives on every fixed inner ball. All bounds are derived
from the original data, including at the own bubble's center. -/
theorem uniform_normalized_base_jets {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) :
    ∃P M:ℝ,0<P ∧ 0<M ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let δ:=Real.exp (-L)
      let A:=amplitudeU d.p (d.κ*d.p) L
      let B:=amplitudeV d.p (d.κ*d.p) L
      let bU:=fun y:E=>(d.κ*d.p/A)*d.sumU (d.ξ i+δ•y)-d.κ*d.p
      let bV:=fun y:E=>(d.p/B)*d.sumV (d.ξ i+δ•y)-d.p
      MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
      ContDiffOn ℝ 2 bU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 bV (ball 0 (2*R)) ∧
      ∀y∈ball (0:E) (2*R),∀n:ℕ,1≤n→n≤2→
        ‖iteratedFDeriv ℝ n bU y‖+‖iteratedFDeriv ℝ n bV y‖≤M := by
  obtain ⟨PE,C,hPE,hC,herror⟩ := uniform_normalized_background_error_jets hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨PS,hPS,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  let M := (1+Real.exp u)*(2*R+5)+C
  have hM:0<M := by dsimp [M]; positivity
  refine ⟨PE+PS,M,by positivity,hM,?_⟩
  intro d hp i L δ A B bU bV
  let a := matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  let eU := fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
  let eV := fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
  obtain ⟨hd1,_hpoint,hmap,heU,heV,hejets⟩ := herror d (by linarith) i
  have hs := hshift d.p d.κ (d.z i).2 (by linarith) d.hκ (d.hz i).2
  have ha := finitePower_compact_planar_jets a d.hp d.hq hs.2 (by positivity : 0≤2*R)
  have hi := actual_normalized_background_formulas d i
  have hiU : bU=(fun y:E=>a.u ‖y‖+eU y) := hi.1
  have hiV : bV=(fun y:E=>a.v ‖y‖+eV y) := hi.2
  have hbu : ContDiffOn ℝ 2 bU (ball 0 (2*R)) := by
    rw [hiU]
    exact ha.1.contDiffOn.add heU
  have hbv : ContDiffOn ℝ 2 bV (ball 0 (2*R)) := by
    rw [hiV]
    exact ha.2.1.contDiffOn.add heV
  refine ⟨hmap,hbu,hbv,?_⟩
  intro y hy n hn hn2
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn2
  have hyR:‖y‖≤2*R := by
    have hh:‖y‖<2*R := by simpa only [mem_ball,dist_zero_right] using hy
    exact hh.le
  have hpjets := finitePower_compact_iterated_jets a d.hp d.hq hs.2
    (by positivity : 0≤2*R) hyR hn hn2
  have hej := hejets y (ball_subset_closedBall hy) n hn hn2
  have heC : C*δ≤C := mul_le_of_le_one_right hC.le hd1
  have heUa : ContDiffAt ℝ n eU y := ((heU y hy).contDiffAt (isOpen_ball.mem_nhds hy)).of_le hn'
  have heVa : ContDiffAt ℝ n eV y := ((heV y hy).contDiffAt (isOpen_ball.mem_nhds hy)).of_le hn'
  rw [hiU,hiV,fun_iteratedFDeriv_add_apply (ha.1.contDiffAt.of_le hn') heUa,
    fun_iteratedFDeriv_add_apply (ha.2.1.contDiffAt.of_le hn') heVa]
  dsimp only [M]
  have hnu := norm_add_le (iteratedFDeriv ℝ n (fun x:E=>a.u ‖x‖) y) (iteratedFDeriv ℝ n eU y)
  have hnv := norm_add_le (iteratedFDeriv ℝ n (fun x:E=>a.v ‖x‖) y) (iteratedFDeriv ℝ n eV y)
  linarith

end PlanarArxiv.Construction
