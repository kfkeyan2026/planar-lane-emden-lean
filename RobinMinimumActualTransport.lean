import RobinMinimumCoordinateTransport
import NormalizedBoundaryRigidTube

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A global smooth actual transport. Compact support lies strictly inside
the prescribed domain, and the source neighborhood is translated exactly. -/
structure AreaTransport (Ω : Set E) (a b : E) where
  map : E ≃ₜ E
  preserves : MeasurePreserving map volume volume
  smooth : ContDiff ℝ ∞ map
  smooth_inv : ContDiff ℝ ∞ map.symm
  supportSet : Set E
  compact_supportSet : IsCompact supportSet
  supportSet_subset : supportSet ⊆ Ω
  fixed_outside : ∀x,x∉supportSet → map x=x
  mapsTo : MapsTo map Ω Ω
  inverse_mapsTo : MapsTo map.symm Ω Ω
  radius : ℝ
  radius_pos : 0 < radius
  local_translation : ∀x∈ball a radius,map x=x+(b-a)
  bound : ℝ
  bound_pos : 0 < bound
  forward_bound : ∀x y,‖map x-map y‖ ≤ bound*‖x-y‖
  reverse_bound : ∀x y,‖x-y‖ ≤ bound*‖map x-map y‖

theorem exists_actual_area_transport {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {a b : E} (ha : a∈Ω) (hb : b∈Ω) :
    Nonempty (AreaTransport Ω a b) := by
  let H := coordinatesToPlane
  let O : Set (ℝ × ℝ) := H.symm '' Ω
  have hO : IsOpen O := H.symm.toHomeomorph.isOpenMap _ hΩ
  have hOc : IsPreconnected O := hconn.image H.symm H.symm.continuous.continuousOn
  obtain ⟨T,hT,K,hK,hKO,hfar,hnear⟩ := exists_coordinate_transport hO hOc
    (mem_image_of_mem H.symm ha) (mem_image_of_mem H.symm hb)
  let S : E ≃ₜ E := (H.symm.toHomeomorph.trans T).trans H.toHomeomorph
  have hHinv : MeasurePreserving H.symm volume volume :=
    NormalizedBoundary.plane_coordinates_measurePreserving
  have hH : MeasurePreserving H volume volume :=
    MeasurePreserving.symm H.symm.toHomeomorph.toMeasurableEquiv hHinv
  have hSK : ∀x,x∉H '' K → S x=x := by
    intro x hx
    have hk : H.symm x∉K := by
      intro hk
      exact hx ⟨H.symm x,hk,H.apply_symm_apply x⟩
    change H (T (H.symm x))=x
    rw [hfar _ hk,H.apply_symm_apply]
  have hKΩ : H '' K ⊆ Ω := by
    rintro x ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := hKO hy
    rw [←he,H.apply_symm_apply]
    exact hz
  have hmap : MapsTo S Ω Ω := by
    intro x hx
    by_contra hn
    have hf : S (S x)=S x := hSK (S x) (fun h => hn (hKΩ h))
    have he : S x=x := S.injective hf
    exact hn (he.symm ▸ hx)
  have hmapInv : MapsTo S.symm Ω Ω := by
    intro x hx
    by_contra hn
    have hf : S (S.symm x)=S.symm x := hSK (S.symm x) (fun h => hn (hKΩ h))
    rw [S.apply_symm_apply] at hf
    exact hn (hf ▸ hx)
  have hn : ∀ᶠx in 𝓝 a,S x=x+(b-a) := by
    filter_upwards [(H.symm.continuous.tendsto a).eventually hnear] with x hx
    change H (T (H.symm x))=x+(b-a)
    rw [hx,map_add,map_sub,H.apply_symm_apply,H.apply_symm_apply,H.apply_symm_apply]
  obtain ⟨r,hr,hrn⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨CT,hCT⟩ := hT.lipschitz
  obtain ⟨CiT,hCiT⟩ := hT.lipschitz_inv
  let KF : ℝ≥0 := ‖H.toContinuousLinearMap‖₊*(CT*‖H.symm.toContinuousLinearMap‖₊)
  let KI : ℝ≥0 := ‖H.toContinuousLinearMap‖₊*(CiT*‖H.symm.toContinuousLinearMap‖₊)
  have hS : LipschitzWith KF S := H.lipschitz.comp (hCT.comp H.symm.lipschitz)
  have hSi : LipschitzWith KI S.symm := H.lipschitz.comp (hCiT.comp H.symm.lipschitz)
  let C : ℝ := 1+(KF:ℝ)+(KI:ℝ)
  have hC : 0 < C := by dsimp [C];positivity
  have hKF : (KF:ℝ) ≤ C := by
    dsimp only [C]
    linarith [KI.coe_nonneg]
  have hKI : (KI:ℝ) ≤ C := by
    dsimp only [C]
    linarith [KF.coe_nonneg]
  refine ⟨⟨S,hH.comp (hT.preserves.comp hHinv),
    H.contDiff.comp (hT.smooth.comp H.symm.contDiff),
    H.contDiff.comp (hT.smooth_inv.comp H.symm.contDiff),
    H '' K,hK.image H.continuous,hKΩ,hSK,hmap,hmapInv,r,hr,hrn,C,hC,?_,?_⟩⟩
  · intro x y
    exact (hS.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right hKF (norm_nonneg _))
  · intro x y
    have hb := hSi.norm_sub_le (S x) (S y)
    rw [S.symm_apply_apply,S.symm_apply_apply] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hKI (norm_nonneg _))

end PlanarPDE.RobinMinimum
