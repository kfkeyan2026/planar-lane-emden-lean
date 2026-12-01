import PaperNonlinearNormalizedErrorIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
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

/-- The same genuine normalized background errors, including their values,
first derivatives and second derivatives, are uniformly small on fixed
inner balls. No target normalized error or derivative estimate is assumed. -/
theorem uniform_normalized_background_error_C2_small {N:ℕ} {Ω:Set E}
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
      ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
      ∀y∈closedBall (0:E) (2*R),
        |eU y|+|eV y|+‖fderiv ℝ eU y‖+‖fderiv ℝ eV y‖+
          ‖iteratedFDeriv ℝ 2 eU y‖+‖iteratedFDeriv ℝ 2 eV y‖≤C*(δ+ε^(m-2)) := by
  obtain ⟨PE,D,hPE,hD,herror⟩ := uniform_normalized_background_error_jets hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨G,hG,hnorm⟩ := uniform_actual_normalized_bounds (n:=N) hΩ hb hgraph hk₀ hk hH hCg hCr
  let V:=G*(2*R+1)
  have hV:0<V := by dsimp [V]; positivity
  refine ⟨PE+2+2/k₀,2*V+2*D,by positivity,by positivity,?_⟩
  intro d hp i L δ A B ε eU eV
  have hdiv:0<2/k₀ := by positivity
  have hpE:PE≤d.p := by linarith
  have hp0:0<d.p := by linarith [d.hp]
  have hp₂:2≤d.p := by linarith
  have hq₂:2≤d.κ*d.p := by
    have hkP : 2/k₀≤d.p := by linarith
    have hkP' := (div_le_iff₀ hk₀).mp hkP
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0.le]
  obtain ⟨_hd1,hpoint,_hmap,heU,heV,hjets⟩ := herror d hpE i
  refine ⟨heU,heV,?_⟩
  intro y hy
  have hd:0<δ := Real.exp_pos _
  have heps:0≤ε^(m-2) := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hxnorm:‖d.ξ i+δ•y-d.ξ i‖≤ρ/2 := by
    simpa only [mem_closedBall,dist_eq_norm] using hpoint y hy
  have hx3:d.ξ i+δ•y∈ball (d.ξ i) (3*ρ) := by
    rw [mem_ball,dist_eq_norm]; linarith
  have hv := hnorm d.p d.κ hp₂ hq₂ d.hκ d.hp d.hq d.ξ d.z d.RU d.RV i (d.hz i).1
    (d.ξ i+δ•y) (m-2) (d.herr i _ hx3) (d.hrem i _ hx3)
  have he := d.actual_localBackgroundRemainder_normalized i (d.ξ i+δ•y)
  have hvalU : |eU y|≤G*(‖d.ξ i+δ•y-d.ξ i‖+ε^(m-2)) := by
    change |(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)|≤_
    rw [he.1]
    exact hv.1
  have hvalV : |eV y|≤G*(‖d.ξ i+δ•y-d.ξ i‖+ε^(m-2)) := by
    change |(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)|≤_
    rw [he.2]
    exact hv.2
  have hyR:‖y‖≤2*R := by simpa only [mem_closedBall,dist_zero_right] using hy
  have hdist : ‖d.ξ i+δ•y-d.ξ i‖≤δ*(2*R) := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hyR hd.le
  have hval : G*(‖d.ξ i+δ•y-d.ξ i‖+ε^(m-2))≤V*(δ+ε^(m-2)) := by
    dsimp [V]
    have h1 := mul_le_mul_of_nonneg_left hdist hG.le
    have h2 := mul_nonneg (mul_nonneg hG.le (by positivity : 0≤2*R)) heps
    nlinarith only [h1,h2,mul_nonneg hG.le hd.le]
  have h1 : ‖fderiv ℝ eU y‖+‖fderiv ℝ eV y‖≤D*δ := by
    simpa only [norm_iteratedFDeriv_one] using hjets y hy 1 (by omega) (by omega)
  have h2 : ‖iteratedFDeriv ℝ 2 eU y‖+‖iteratedFDeriv ℝ 2 eV y‖≤D*δ :=
    hjets y hy 2 (by omega) (by omega)
  have hDval : D*δ≤D*(δ+ε^(m-2)) := by nlinarith only [mul_nonneg hD.le heps]
  nlinarith only [hvalU.trans hval,hvalV.trans hval,h1.trans hDval,h2.trans hDval]

end PlanarArxiv.Construction
