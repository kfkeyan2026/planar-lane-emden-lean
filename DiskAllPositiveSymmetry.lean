import DiskAllPositiveContinuation
import DiskAllPositiveContinuous
import DiskAllPositiveReflectionRadial

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.DiskAllPositive
open NormalizedBoundary

theorem center_reflection_neg {e : Plane} (he : ‖e‖ = 1) (x : Plane) :
    planeReflection (-e) 0 x = planeReflection e 0 x := by
  rw [planeReflection_formula (by simpa only [norm_neg] using he), planeReflection_formula he]
  simp only [inner_neg_left, zero_sub, neg_neg, smul_neg]
  module

/-- Opposite moving-plane directions give equality for the same solution. -/
theorem center_reflection_symmetry {p q : ℝ} (S : Solution unitDisk p q)
    (hu : Continuous S.u) (hv : Continuous S.v) (hp : 1 < p) (hq : 1 < q) :
    ∀ e : Plane, ‖e‖ = 1 → ∀ x ∈ unitDisk.region,
      S.u (planeReflection e 0 x) = S.u x ∧ S.v (planeReflection e 0 x) = S.v x := by
  have hleft (e : Plane) (he : ‖e‖ = 1) (x : Plane) (hx : x ∈ unitDisk.region)
      (hh : ⟪e,x⟫_ℝ < 0) :
      S.u (planeReflection e 0 x) = S.u x ∧ S.v (planeReflection e 0 x) = S.v x := by
    have hcap : x ∈ reflectionCap unitDisk.region e 0 := ⟨hx,hh⟩
    have hrx := disk_cap_reflects he (le_refl 0) hcap
    have he' : ‖-e‖ = 1 := by simpa only [norm_neg] using he
    have hrh : ⟪-e,planeReflection e 0 x⟫_ℝ < 0 := by
      rw [inner_neg_left, planeReflection_coordinate he]
      linarith
    have h₁ := reflected_order_center S hu hv hp hq he x hcap
    have h₂ := reflected_order_center S hu hv hp hq he' _ ⟨hrx,hrh⟩
    rw [center_reflection_neg he, planeReflection_involutive he 0] at h₂
    exact ⟨le_antisymm h₂.1 h₁.1,le_antisymm h₂.2 h₁.2⟩
  intro e he x hx
  rcases lt_trichotomy ⟪e,x⟫_ℝ 0 with hh | hh | hh
  · exact hleft e he x hx hh
  · rw [planeReflection_fixed he hh]
    exact ⟨rfl,rfl⟩
  · have he' : ‖-e‖ = 1 := by simpa only [norm_neg] using he
    have hn : ⟪-e,x⟫_ℝ < 0 := by rw [inner_neg_left]; linarith
    simpa only [center_reflection_neg he] using hleft (-e) he' x hx hn

/-- Every original positive classical disk solution is radial. Continuity
extensions are eliminated by their exact equality on the original closure. -/
theorem actual_disk_radial {p q : ℝ} (S : Solution unitDisk p q)
    (hp : 1 < p) (hq : 1 < q) :
    PlanarRadial.RadialOnDisk S.u ∧ PlanarRadial.RadialOnDisk S.v := by
  obtain ⟨T,hu,hv,hueq,hveq⟩ := continuous_disk_representative S
  have hs := center_reflection_symmetry T hu hv hp hq
  have hru := radialOnDisk_of_center_reflections T.u (fun e he x hx => (hs e he x hx).1)
  have hrv := radialOnDisk_of_center_reflections T.v (fun e he x hx => (hs e he x hx).2)
  constructor
  · intro x y hx hy hh
    rw [← hueq (subset_closure hx), ← hueq (subset_closure hy)]
    exact hru x y hx hy hh
  · intro x y hx hy hh
    rw [← hveq (subset_closure hx), ← hveq (subset_closure hy)]
    exact hrv x y hx hy hh

end PlanarPDE.DiskAllPositive
