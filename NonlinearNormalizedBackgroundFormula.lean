import NonlinearBackgroundLocalJets
import NonlinearProfilePlanarJets
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Rescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem norm_iteratedFDeriv_positive_affine_rescale (f:E→ℝ) (ξ:E) {δ a:ℝ}
    (hd:0<δ) (ha:0<a) (n:ℕ) (y:E) :
    ‖iteratedFDeriv ℝ n (fun z=>a*f (ξ+δ•z)) y‖=
      (a*δ^n)*‖iteratedFDeriv ℝ n f (ξ+δ•y)‖ := by
  have he := DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    (fun x:E=>f (ξ+x)) δ a hd.ne' ha.ne' n y
  simpa only [smul_eq_mul,iteratedFDeriv_comp_add_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos ha (pow_pos hd _))] using congrArg norm he

theorem normalized_physical_cell_identity (w:ℝ→ℝ) (ξ:E) {δ A q:ℝ}
    (hd:0<δ) (hA:0<A) (hq:0<q) (y:E) :
    (q/A)*physicalRadialComponent A q δ ξ w (ξ+δ•y)-q=w ‖y‖ := by
  simp only [physicalRadialComponent,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have hr : δ⁻¹*(δ*‖y‖)=‖y‖ := by field_simp
  rw [hr]
  field_simp
  ring

theorem actual_normalized_background_formulas {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω} {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) :
    let L:=d.p*concentrationRate d.κ+(d.z i).1
    let δ:=Real.exp (-L)
    let A:=amplitudeU d.p (d.κ*d.p) L
    let B:=amplitudeV d.p (d.κ*d.p) L
    let a:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
    (fun y:E=>(d.κ*d.p/A)*d.sumU (d.ξ i+δ•y)-d.κ*d.p)=
      (fun y=>a.u ‖y‖+(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)) ∧
    (fun y:E=>(d.p/B)*d.sumV (d.ξ i+δ•y)-d.p)=
      (fun y=>a.v ‖y‖+(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)) := by
  dsimp only
  have hi := d.sum_eq_cell_add_localBackgroundRemainder i
  constructor
  · funext y
    have he := normalized_physical_cell_identity
      (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).u (d.ξ i)
      (δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))
      (A:=amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1))
      (q:=d.κ*d.p) (Real.exp_pos _) (Real.exp_pos _) (by linarith [d.hq]) y
    rw [hi.1]
    change _ = _ at he
    change (d.κ*d.p/_)*(matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i _+_)-_= _
    change (d.κ*d.p/_)*matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i _-_= _ at he
    nlinarith only [he]
  · funext y
    have he := normalized_physical_cell_identity
      (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).v (d.ξ i)
      (δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))
      (A:=amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1))
      (q:=d.p) (Real.exp_pos _) (Real.exp_pos _) (by linarith [d.hp]) y
    rw [hi.2]
    change (d.p/_)*(matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i _+_)-_= _
    change (d.p/_)*matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i _-_= _ at he
    nlinarith only [he]

end RadialPower.NonlinearFixedPoint
