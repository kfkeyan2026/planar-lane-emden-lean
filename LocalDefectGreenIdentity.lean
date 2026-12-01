import LinearPhysicalDiskCenter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physicalCircle_eq_normal (ξ : E) (r θ : ℝ) :
    physicalCircle ξ r θ = ξ+r • physicalNormal θ := by
  have hp : Complex.polarCoord.symm (r,θ) = r • Complex.polarCoord.symm (1,θ) := by
    apply Complex.ext <;> simp [Complex.polarCoord_symm_apply]
  simp only [physicalCircle,physicalComplexChart,physicalNormal,hp,map_smul]

theorem physicalCircle_affine_scale (ξ : E) {ρ δ : ℝ} (hδ : δ ≠ 0) (θ : ℝ) :
    ξ+δ • physicalCircle (0 : E) (ρ/δ) θ = physicalCircle ξ ρ θ := by
  rw [physicalCircle_eq_normal,zero_add,smul_smul,physicalCircle_eq_normal]
  congr 2
  field_simp

/-- The exact local logarithmic Green balance in the rescaled disk. True
source and logarithmic-source integrability are conclusions of the PDE. -/
theorem normalized_local_green_balance {S : Set E} (hS : IsOpen S)
    {U f : E → ℝ} (hU : ContDiffOn ℝ 2 U S)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hball : closedBall (0 : E) (ρ/δ) ⊆ S)
    (he : ∀ y ∈ S,-Laplacian.laplacian U y = f y) :
    IntegrableOn f (ball (0 : E) (ρ/δ)) ∧
    IntegrableOn (fun y => Real.log ‖y‖*f y) (ball (0 : E) (ρ/δ)) ∧
    U 0 = (∫ θ in -Real.pi..Real.pi,U (physicalCircle 0 (ρ/δ) θ))/(2*Real.pi)+
      ((∫ y in ball (0 : E) (ρ/δ),f y)/(2*Real.pi))*(Real.log ρ+Real.log (1/δ))-
      (∫ y in ball (0 : E) (ρ/δ),Real.log ‖y‖*f y)/(2*Real.pi) := by
  obtain ⟨hi,hlog,hgreen⟩ := physical_disk_center_green_formula hS hU
    (div_pos hρ hδ) hball (fun y hy => he y (hball hy))
  simp only [sub_zero] at hlog hgreen
  refine ⟨hi,hlog,?_⟩
  have hπ : 2*Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hl : Real.log (ρ/δ) = Real.log ρ+Real.log (1/δ) := by
    rw [Real.log_div hρ.ne' hδ.ne']
    simp only [one_div,Real.log_inv,sub_eq_add_neg]
  calc
    U 0 = ((∫ θ in -Real.pi..Real.pi,U (physicalCircle 0 (ρ/δ) θ))+
      Real.log (ρ/δ)*(∫ y in ball (0 : E) (ρ/δ),f y)-
      (∫ y in ball (0 : E) (ρ/δ),Real.log ‖y‖*f y))/(2*Real.pi) := by
        apply (eq_div_iff hπ).mpr
        simpa only [mul_comm] using hgreen
    _ = _ := by rw [hl]; ring

end RadialPower.LocalDefects
