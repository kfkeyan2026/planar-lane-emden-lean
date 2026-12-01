import TubeModulationPhysicalCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace RadialPower.TubeModulation
open Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Coordinate-column bounds control a finite native sup-norm operator
with arbitrary normed codomain, including a pair of actual BCF functions. -/
theorem native_operator_norm_of_column_bounds {ι Y:Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L:(ι→ℝ)→L[ℝ]Y) {C:ℝ} (hC:0≤C)
    (hc:∀i,‖L (Pi.single i 1)‖≤C) : ‖L‖≤(Fintype.card ι:ℝ)*C := by
  apply L.opNorm_le_bound (by positivity)
  intro t
  have he:L t=∑i,t i • L (Pi.single i 1):=by
    conv_lhs => rw [pi_eq_sum_univ' t]
    simp only [map_sum,map_smul]
  rw [he]
  calc
    _ ≤ ∑i,‖t i • L (Pi.single i 1)‖:=norm_sum_le _ _
    _ ≤ ∑_i:ι,‖t‖*C:=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm t i) (hc i) (norm_nonneg _) (norm_nonneg t)
    _ = ((Fintype.card ι:ℝ)*C)*‖t‖:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- True coordinate derivative bounds imply a native configuration
operator bound after the fixed physical-scale reparametrization. -/
theorem scaled_configuration_fderiv_bound {N:ℕ} {Y:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p:ℝ) (δ:Fin N→ℝ) (ξ₀:Fin N→E) (B:(Fin N→E)→Y) (t:Fin N×Fin 2→ℝ)
    (hB:DifferentiableAt ℝ B (physicalCenterMap p δ ξ₀ t))
    {C:ℝ} (hC:0≤C)
    (hc:∀i:Fin N,∀k:Fin 2,
      ‖(p*δ i) • fderiv ℝ B (physicalCenterMap p δ ξ₀ t)
        (configurationCoordinateDirection i k)‖≤C) :
    HasFDerivAt (B ∘ physicalCenterMap p δ ξ₀)
      ((fderiv ℝ B (physicalCenterMap p δ ξ₀ t)).comp (physicalCenterScale p δ)) t ∧
    ‖fderiv ℝ (B ∘ physicalCenterMap p δ ξ₀) t‖≤(2*(N:ℝ))*C := by
  have hd:=hB.hasFDerivAt.comp t (physicalCenterMap_hasFDerivAt p δ ξ₀ t)
  refine ⟨hd,?_⟩
  rw [hd.fderiv]
  have hnorm:=native_operator_norm_of_column_bounds
    ((fderiv ℝ B (physicalCenterMap p δ ξ₀ t)).comp (physicalCenterScale p δ)) hC
    (fun ν=>by simpa only [ContinuousLinearMap.comp_apply,physicalCenterScale_single,map_smul] using hc ν.1 ν.2)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_comm (N:ℝ) 2] using hnorm

/-- The actual scaled background is Lipschitz on any fixed convex scaled
neighbourhood, including the positive uniqueness ball when discrepancy is zero. -/
theorem scaled_background_lipschitz {N:ℕ} {Y:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p:ℝ) (δ:Fin N→ℝ) (ξ₀:Fin N→E) (B:(Fin N→E)→Y)
    {S:Set (Fin N×Fin 2→ℝ)} (hS:Convex ℝ S)
    (hB:∀t∈S,ContDiffAt ℝ 1 B (physicalCenterMap p δ ξ₀ t))
    {C:ℝ} (hC:0≤C)
    (hc:∀t∈S,∀i:Fin N,∀k:Fin 2,
      ‖(p*δ i) • fderiv ℝ B (physicalCenterMap p δ ξ₀ t)
        (configurationCoordinateDirection i k)‖≤C) :
    ContDiffOn ℝ 1 (B ∘ physicalCenterMap p δ ξ₀) S ∧
    ∀s∈S,∀t∈S,
      ‖B (physicalCenterMap p δ ξ₀ t)-B (physicalCenterMap p δ ξ₀ s)‖≤
        ((2*(N:ℝ))*C)*‖t-s‖ := by
  have hd t ht:=(scaled_configuration_fderiv_bound p δ ξ₀ B t
    ((hB t ht).differentiableAt (by norm_num)) hC (hc t ht))
  refine ⟨?_,?_⟩
  · intro t ht
    exact ((hB t ht).comp t (contDiffAt_const.add (physicalCenterScale p δ).contDiff.contDiffAt)).contDiffWithinAt
  · intro s hs t ht
    exact hS.norm_image_sub_le_of_norm_fderiv_le (fun t ht=>(hd t ht).1.differentiableAt)
      (fun t ht=>(hd t ht).2) hs ht

end RadialPower.TubeModulation
