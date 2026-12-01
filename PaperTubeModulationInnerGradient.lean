import TubeModulationGramEquiv
import TubeModulationPhysicalGradient
import PaperNonlinearBackgroundHarmonicJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open NonlinearFixedPoint ProjectionTail LinearInverse ProjectionCell ProjectionSpatial Residual Matching Geometric
  MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)}

theorem actual_scale_cross_bound
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K) (i j:Fin N) :
    Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))/
      Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)) ≤ Real.exp (2*H) := by
  rw [←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith [(abs_le.mp (d.hz i).1).1,(abs_le.mp (d.hz j).1).2]

theorem actual_scale_le_exp_bound (hk₀:0<k₀)
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K) (i:Fin N) :
    Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)) ≤ Real.exp H := by
  apply Real.exp_le_exp.mpr
  have hk:0<d.κ:=hk₀.trans_le d.hκ.1
  have hl:0<concentrationRate d.κ:=by unfold concentrationRate; positivity
  have hp:0<d.p:=zero_lt_one.trans d.hp
  nlinarith [(abs_le.mp (d.hz i).1).1]

/-- The sum of the actual cells has the same uniform scaled gradient bound
at every spatial point; cross-bubble scales are compared from the actual
bounded matching offsets. -/
theorem actual_cell_sum_scaled_gradient {l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm : 2 < m) (hH:0≤H) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i x,
      d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))*
        (‖fderiv ℝ d.cellSumU x‖+‖fderiv ℝ d.cellSumV x‖)≤C := by
  obtain ⟨P,C,hP,hC,hcell⟩:=actual_cell_scaled_gradient hJ hk₀ hk hm hH
  refine ⟨P,(N+1)*Real.exp (2*H)*C,hP,by positivity,?_⟩
  intro d hp i x
  let δ:=fun j:Fin N=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
  have hp0:0<d.p:=zero_lt_one.trans d.hp
  have hδ:∀j,0<δ j:=fun _=>Real.exp_pos _
  have hc j:=hcell d.p d.κ hp d.hκ d.hp d.hq d.ξ d.z d.hz j x
  have hb j : d.p*δ i*(‖fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j) x‖+
      ‖fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j) x‖)≤Real.exp (2*H)*C := by
    calc
      _ = (δ i/δ j)*(d.p*δ j*(‖fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j) x‖+
          ‖fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j) x‖)) := by
        field_simp [(hδ j).ne']
      _ ≤ (δ i/δ j)*C := mul_le_mul_of_nonneg_left (hc j) (by positivity)
      _ ≤ Real.exp (2*H)*C := mul_le_mul_of_nonneg_right (actual_scale_cross_bound d i j) hC.le
  have hsumU : fderiv ℝ d.cellSumU x=∑j,fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j) x := by
    exact fderiv_fun_sum (fun j _=>(matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.differentiable (by norm_num) x)
  have hsumV : fderiv ℝ d.cellSumV x=∑j,fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j) x := by
    exact fderiv_fun_sum (fun j _=>(matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.differentiable (by norm_num) x)
  rw [hsumU,hsumV]
  calc
    _ ≤ (d.p*δ i)*((∑j,‖fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j) x‖)+
        ∑j,‖fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j) x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) (by positivity)
    _ = ∑j,d.p*δ i*(‖fderiv ℝ (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j) x‖+
        ‖fderiv ℝ (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j) x‖) := by
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ ∑_j:Fin N,Real.exp (2*H)*C := Finset.sum_le_sum (fun j _=>hb j)
    _ ≤ (N+1)*Real.exp (2*H)*C := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      nlinarith [Real.exp_pos (2*H)]

/-- The same actual projected sum has a scaled gradient bound in every
core ball. Its harmonic offset is estimated from the original Poisson
data, rather than assumed small. -/
theorem actual_background_inner_scaled_gradient {l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i j x,
      x∈closedBall (d.ξ j) (ρ/2)→
      d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))*
        (‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖)≤C := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hcell⟩:=actual_cell_sum_scaled_gradient
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hg:=hg) (ρ:=ρ) (Cg:=Cg) (Cr:=Cr) (K:=K) hJ hk₀ hk hm hH
  obtain ⟨P₁,C₁,hP₁,hC₁,harm⟩:=ActualLinearBackground.uniform_harmonic_offsets_jets
    (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) hJ hk₀ hk hm hρ hH hCg hCr hinside hsep
  refine ⟨P₀+P₁,C₀+Real.exp H*C₁,by positivity,by positivity,?_⟩
  intro d hp i j x hx
  have hp0:0<d.p:=zero_lt_one.trans d.hp
  let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hδ:0<δ:=Real.exp_pos _
  obtain ⟨hu,hv,hh⟩:=harm d (by linarith) j x hx
  have hh1:=hh 1 (by norm_num)
  simp only [norm_iteratedFDeriv_one] at hh1
  have hc:=hcell d (by linarith) i x
  have hUid:d.sumU=(fun y=>d.cellSumU y+d.harmonicOffsetU y):=by
    funext y; simp only [ActualLinearBackground.harmonicOffsetU]; ring
  have hVid:d.sumV=(fun y=>d.cellSumV y+d.harmonicOffsetV y):=by
    funext y; simp only [ActualLinearBackground.harmonicOffsetV]; ring
  have hderU:fderiv ℝ d.sumU x=fderiv ℝ d.cellSumU x+fderiv ℝ d.harmonicOffsetU x:=by
    rw [hUid]
    exact ((d.cell_sums_contDiff.1.differentiable (by norm_num) x).hasFDerivAt.add
      (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hderV:fderiv ℝ d.sumV x=fderiv ℝ d.cellSumV x+fderiv ℝ d.harmonicOffsetV x:=by
    rw [hVid]
    exact ((d.cell_sums_contDiff.2.differentiable (by norm_num) x).hasFDerivAt.add
      (hv.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hderU,hderV]
  have htU:=norm_add_le (fderiv ℝ d.cellSumU x) (fderiv ℝ d.harmonicOffsetU x)
  have htV:=norm_add_le (fderiv ℝ d.cellSumV x) (fderiv ℝ d.harmonicOffsetV x)
  calc
    _ ≤ d.p*δ*((‖fderiv ℝ d.cellSumU x‖+‖fderiv ℝ d.cellSumV x‖)+
        (‖fderiv ℝ d.harmonicOffsetU x‖+‖fderiv ℝ d.harmonicOffsetV x‖)) :=
      mul_le_mul_of_nonneg_left (by linarith only [htU,htV]) (by positivity)
    _ ≤ C₀+d.p*δ*(C₁/d.p) := by rw [mul_add]; exact add_le_add hc (mul_le_mul_of_nonneg_left hh1 (by positivity))
    _ = C₀+δ*C₁ := by field_simp [hp0.ne']
    _ ≤ C₀+Real.exp H*C₁ := add_le_add_right (mul_le_mul_of_nonneg_right (actual_scale_le_exp_bound hk₀ d i) hC₁.le) _

end PlanarArxiv.Construction

