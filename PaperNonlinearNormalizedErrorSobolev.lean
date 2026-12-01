import PaperNonlinearNormalizedErrorSmall
import NonlinearBoundedJetSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff ENNReal BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual normalized matching errors have genuine weak derivatives through
order two and a common quantitative smallness bound. -/
theorem uniform_actual_normalized_error_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let δ:=Real.exp (-L)
      let A:=amplitudeU d.p (d.κ*d.p) L
      let B:=amplitudeV d.p (d.κ*d.p) L
      let ε:=Real.exp (-(d.p*concentrationRate d.κ))
      let eU:=fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
      let eV:=fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
      ∃wf:DeGiorgi.MemW1pWitness 2 eU (ball (0:E) (2*R)),
      ∃wfd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wf.weakGrad x j) (ball (0:E) (2*R)),
      ∃wg:DeGiorgi.MemW1pWitness 2 eV (ball (0:E) (2*R)),
      ∃wgd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wg.weakGrad x j) (ball (0:E) (2*R)),
        w22Size wf wfd+w22Size wg wgd≤C*(δ+ε^(m-2)) := by
  obtain ⟨P,D,hP,hD,hjets⟩ := uniform_normalized_background_error_C2_small hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  let V:=(volume (ball (0:E) (2*R))).toReal^(1/2:ℝ)
  have hV:0≤V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨P,18*D*V+1,hP,by positivity,?_⟩
  intro d hp i L δ A B ε eU eV
  obtain ⟨hf,hg,hbnd⟩ := hjets d hp i
  have hs:0≤δ+ε^(m-2) := add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.exp_pos _).le _)
  have hA:0≤D*(δ+ε^(m-2)) := mul_nonneg hD.le hs
  have hbF : ∀x∈ball (0:E) (2*R),∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n eU x‖≤D*(δ+ε^(m-2)) := by
    intro x hx n hn
    have hh := hbnd x (ball_subset_closedBall hx)
    interval_cases n
    · simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      linarith [abs_nonneg (eV x),norm_nonneg (fderiv ℝ eU x),norm_nonneg (fderiv ℝ eV x),
        norm_nonneg (iteratedFDeriv ℝ 2 eU x),norm_nonneg (iteratedFDeriv ℝ 2 eV x)]
    · simp only [norm_iteratedFDeriv_one]
      linarith [abs_nonneg (eU x),abs_nonneg (eV x),norm_nonneg (fderiv ℝ eV x),
        norm_nonneg (iteratedFDeriv ℝ 2 eU x),norm_nonneg (iteratedFDeriv ℝ 2 eV x)]
    · linarith [abs_nonneg (eU x),abs_nonneg (eV x),norm_nonneg (fderiv ℝ eU x),
        norm_nonneg (fderiv ℝ eV x),norm_nonneg (iteratedFDeriv ℝ 2 eV x)]
  have hbG : ∀x∈ball (0:E) (2*R),∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n eV x‖≤D*(δ+ε^(m-2)) := by
    intro x hx n hn
    have hh := hbnd x (ball_subset_closedBall hx)
    interval_cases n
    · simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      linarith [abs_nonneg (eU x),norm_nonneg (fderiv ℝ eU x),norm_nonneg (fderiv ℝ eV x),
        norm_nonneg (iteratedFDeriv ℝ 2 eU x),norm_nonneg (iteratedFDeriv ℝ 2 eV x)]
    · simp only [norm_iteratedFDeriv_one]
      linarith [abs_nonneg (eU x),abs_nonneg (eV x),norm_nonneg (fderiv ℝ eU x),
        norm_nonneg (iteratedFDeriv ℝ 2 eU x),norm_nonneg (iteratedFDeriv ℝ 2 eV x)]
    · linarith [abs_nonneg (eU x),abs_nonneg (eV x),norm_nonneg (fderiv ℝ eU x),
        norm_nonneg (fderiv ℝ eV x),norm_nonneg (iteratedFDeriv ℝ 2 eU x)]
  obtain ⟨wf,wfd,hfN⟩ := bounded_two_jets_w22 isOpen_ball isBounded_ball hf hA hbF
  obtain ⟨wg,wgd,hgN⟩ := bounded_two_jets_w22 isOpen_ball isBounded_ball hg hA hbG
  refine ⟨wf,wfd,wg,wgd,?_⟩
  change w22Size wf wfd≤9*(D*(δ+ε^(m-2)))*V at hfN
  change w22Size wg wgd≤9*(D*(δ+ε^(m-2)))*V at hgN
  nlinarith only [hfN,hgN,hs]

end PlanarArxiv.Construction
