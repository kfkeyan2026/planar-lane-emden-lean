import TubeModulationPhysicalCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology
namespace RadialPower.TubeModulation
open ConstructedNondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual physical rescaling is invertible, with the literal
coordinate inverse dividing by each center's own positive p*delta_i. -/
def physicalCenterEquiv {N:ℕ} {p:ℝ} (hp:0<p) (δ:Fin N→ℝ) (hδ:∀i,0<δ i) :
    (Fin N×Fin 2→ℝ)≃L[ℝ](Fin N→E) :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap:=(physicalCenterScale p δ).toLinearMap
    invFun:=fun ξ ν=>(p*δ ν.1)⁻¹*ξ ν.1 ν.2
    left_inv:=by
      intro t
      funext ν
      change (p*δ ν.1)⁻¹*((p*δ ν.1)*t ν)=t ν
      rw [←mul_assoc,inv_mul_cancel₀ (mul_pos hp (hδ ν.1)).ne',one_mul]
    right_inv:=by
      intro ξ
      funext i
      ext k
      change (p*δ i)*((p*δ i)⁻¹*ξ i k)=ξ i k
      rw [←mul_assoc,mul_inv_cancel₀ (mul_pos hp (hδ i)).ne',one_mul] }

theorem physicalCenterEquiv_toCLM {N:ℕ} {p:ℝ} (hp:0<p) (δ:Fin N→ℝ) (hδ:∀i,0<δ i) :
    (physicalCenterEquiv hp δ hδ).toContinuousLinearMap=physicalCenterScale p δ := rfl

theorem physicalCenterEquiv_symm_apply {N:ℕ} {p:ℝ} (hp:0<p) (δ:Fin N→ℝ) (hδ:∀i,0<δ i)
    (ξ:Fin N→E) (ν:Fin N×Fin 2) :
    (physicalCenterEquiv hp δ hδ).symm ξ ν=(p*δ ν.1)⁻¹*ξ ν.1 ν.2 := rfl

theorem physicalCenterMap_inverse {N:ℕ} {p:ℝ} (hp:0<p) (δ:Fin N→ℝ) (hδ:∀i,0<δ i)
    (ξ₀ ξ:Fin N→E) :
    physicalCenterMap p δ ξ₀ ((physicalCenterEquiv hp δ hδ).symm (ξ-ξ₀))=ξ := by
  change ξ₀+physicalCenterEquiv hp δ hδ ((physicalCenterEquiv hp δ hδ).symm (ξ-ξ₀))=ξ
  rw [ContinuousLinearEquiv.apply_symm_apply]
  abel

theorem physicalCenterMap_scaledInverse {N:ℕ} {p:ℝ} (hp:0<p) (δ:Fin N→ℝ) (hδ:∀i,0<δ i)
    (ξ₀:Fin N→E) (t:Fin N×Fin 2→ℝ) :
    (physicalCenterEquiv hp δ hδ).symm (physicalCenterMap p δ ξ₀ t-ξ₀)=t := by
  change (physicalCenterEquiv hp δ hδ).symm (ξ₀+physicalCenterEquiv hp δ hδ t-ξ₀)=t
  rw [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]

/-- The scaled ball is an actual neighbourhood in the original center
space, including when the discrepancy d equals zero. -/
theorem physical_scaled_ball_mem_nhds {N:ℕ} {p:ℝ} (hp:0<p) (δ:Fin N→ℝ) (hδ:∀i,0<δ i)
    (ξ₀:Fin N→E) {r:ℝ} (hr:0<r) :
    {ξ:Fin N→E | ‖(physicalCenterEquiv hp δ hδ).symm (ξ-ξ₀)‖≤r}∈𝓝 ξ₀ := by
  have hc:Continuous (fun ξ:Fin N→E=>(physicalCenterEquiv hp δ hδ).symm (ξ-ξ₀)):=
    (physicalCenterEquiv hp δ hδ).symm.continuous.comp (continuous_id.sub continuous_const)
  have hz:‖(physicalCenterEquiv hp δ hδ).symm (ξ₀-ξ₀)‖<r:=by simpa using hr
  have he:∀ᶠξ in 𝓝 ξ₀,‖(physicalCenterEquiv hp δ hδ).symm (ξ-ξ₀)‖<r:=
    (isOpen_Iio.preimage hc.norm).mem_nhds hz
  filter_upwards [he] with ξ hξ
  exact hξ.le

end RadialPower.TubeModulation
