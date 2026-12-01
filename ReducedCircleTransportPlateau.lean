import CorrectionCircleNeighborhood
import CorrectionOriginalDerivatives
import ReducedGradientRieszDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedC1
open Matching ProjectedLinear TransportCorrection
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Around each original integration circle the whole transport velocity
is locally the constant velocity of that circle's own center. -/
theorem integration_circle_transport_velocity_plateau {N : ℕ} {Ω : Set Plane}
    {ρ : ℝ} (hρ : 0<ρ) (ξ : Fin N → Plane)
    (hinside : ∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (ζ : ℝ → ℝ) (hone : ∀ s : ℝ, 0 ≤ s → s ≤ 13*ρ/4 → ζ s = 1)
    (hcut : ∀ s : ℝ, 7*ρ/2 ≤ s → ζ s = 0) (v : Fin N → Plane)
    (j : Fin N) {x : Plane} (hx : |‖x-ξ j‖-3*ρ|<ρ/8) :
    ∀ᶠ y in 𝓝 x,configurationTransportVelocity ζ ξ v y=v j := by
  classical
  obtain ⟨_hΩ,hgeometry⟩ := integration_circle_neighborhood_geometry hρ ξ hinside hsep j hx
  filter_upwards [ball_mem_nhds x (show 0<ρ/8 by positivity)] with y hy
  have hyown := (hgeometry y hy).1
  have hyj : y∈ball (ξ j) (4*ρ) := by
    rw [mem_ball,dist_eq_norm]
    linarith
  unfold configurationTransportVelocity
  rw [Finset.sum_eq_single j]
  · rw [hone _ (norm_nonneg _) hyown.le,one_smul]
  · intro i _ hij
    have hnot : y∉ball (ξ i) (4*ρ) := fun hi =>
      Set.disjoint_left.mp (hsep j i hij.symm) hyj hi
    have hfar : 4*ρ≤‖y-ξ i‖ := by
      simpa only [mem_ball,dist_eq_norm,not_lt] using hnot
    rw [hcut _ (by linarith),zero_smul]
  · simp

/-- Literal scalar moving derivatives agree on a whole neighborhood with
the same ordinary BCF derivative plus the constant-velocity spatial term. -/
theorem bcf_transport_scalar_plateau_deriv {Ω : Set Plane} (hΩ : IsOpen Ω)
    (F : ℝ → closure Ω →ᵇ ℝ) (D : closure Ω →ᵇ ℝ) (hF : HasDerivAt F D 0)
    (W : Plane → Plane) (v x : Plane) (hx : x∈Ω)
    (hW : ∀ᶠ y in 𝓝 x,W y=v)
    (hbase : ContDiffOn ℝ 1 (closedDatumExtension (F 0)) Ω) :
    (fun y => deriv (fun t:ℝ => closedDatumExtension (F t) (y+t • W y)) 0) =ᶠ[𝓝 x]
      (fun y => closedDatumExtension D y+fderiv ℝ (closedDatumExtension (F 0)) y v) := by
  filter_upwards [hW,hΩ.mem_nhds hx] with y hy hyΩ
  have hY : HasDerivAt (fun t:ℝ => y+t • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have hh := bcf_family_moving_hasDerivAt_interior hΩ F D hF
    (fun t:ℝ => y+t • v) v hY (by simpa using hyΩ)
    (by simpa using (hbase.contDiffAt (hΩ.mem_nhds hyΩ)).differentiableAt (by norm_num))
  simpa only [hy,zero_smul,add_zero] using hh.deriv

/-- The physical gradient derivative is the spatial gradient of the literal
transport derivative, with the equality justified on a cutoff plateau. -/
theorem moving_gradient_eq_gradient_transport {Ω : Set Plane} (hΩ : IsOpen Ω)
    (F : ℝ → closure Ω →ᵇ ℝ) (D : closure Ω →ᵇ ℝ) (hF : HasDerivAt F D 0)
    (W : Plane → Plane) (v x : Plane) (hx : x∈Ω)
    (hW : ∀ᶠ y in 𝓝 x,W y=v)
    (hbase : ContDiffOn ℝ 1 (closedDatumExtension (F 0)) Ω)
    (X : ℝ → Plane) (hX₀ : X 0=x)
    (hmixed : HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (F t)) (X t))
      (fderiv ℝ (fun y => closedDatumExtension D y+
        fderiv ℝ (closedDatumExtension (F 0)) y v) x) 0) :
    HasDerivAt (fun t => DeGiorgi.smoothGradField (closedDatumExtension (F t)) (X t))
      (DeGiorgi.smoothGradField
        (fun y => deriv (fun t:ℝ => closedDatumExtension (F t) (y+t • W y)) 0) x) 0 := by
  have he := bcf_transport_scalar_plateau_deriv hΩ F D hF W v x hx hW hbase
  have hd : HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (F t)) (X t))
      (fderiv ℝ (fun y => deriv (fun t:ℝ => closedDatumExtension (F t) (y+t • W y)) 0) (X 0)) 0 := by
    rw [hX₀,he.fderiv_eq]
    exact hmixed
  simpa only [hX₀] using moving_smoothGradField_transport_hasDerivAt
    (fun t => closedDatumExtension (F t)) X _ 0 hd

end RadialPower.ReducedC1
