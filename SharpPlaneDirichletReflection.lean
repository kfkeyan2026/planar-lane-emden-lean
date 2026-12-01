import SharpDirichletReflection
import SignedGreenLogKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Metric

namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reflection in the first coordinate axis, transported through the actual
Euclidean-plane/complex linear isometry. -/
def planeAxisReflection : E ≃ₗᵢ[ℝ] E :=
  (planeComplex.trans Complex.conjLIE).trans planeComplex.symm

theorem planeComplex_planeAxisReflection (x : E) :
    planeComplex (planeAxisReflection x) = Complex.conjLIE (planeComplex x) := by
  simp [planeAxisReflection]

theorem planeAxisReflection_involutive : Function.Involutive planeAxisReflection := by
  intro x
  apply planeComplex.injective
  simp only [planeComplex_planeAxisReflection]
  change (starRingEnd ℂ) ((starRingEnd ℂ) (planeComplex x)) = planeComplex x
  simp

theorem planeAxisReflection_fixed_iff (x : E) :
    planeAxisReflection x = x ↔ x 1 = 0 := by
  rw [← planeComplex.injective.eq_iff, planeComplex_planeAxisReflection]
  change (starRingEnd ℂ) (planeComplex x) = planeComplex x ↔ x 1 = 0
  rw [Complex.conj_eq_iff_im]
  change (Complex.orthonormalBasisOneI.repr.symm x).im = 0 ↔ x 1 = 0
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

theorem planeAxisReflection_mem_ball (x : E) (R : ℝ) :
    planeAxisReflection x ∈ ball (0 : E) R ↔ x ∈ ball (0 : E) R := by
  simp only [mem_ball, dist_zero_right, planeAxisReflection.norm_map]

theorem planeAxisReflection_mem_closedBall (x : E) (R : ℝ) :
    planeAxisReflection x ∈ closedBall (0 : E) R ↔ x ∈ closedBall (0 : E) R := by
  simp only [mem_closedBall, dist_zero_right, planeAxisReflection.norm_map]

/-- Odd forcing gives an odd continuous representative on the whole closed
disk, including its boundary. The Poisson equation is the actual H01 equation. -/
theorem disk_dirichlet_odd_of_plane_reflection
    {R : ℝ} (hR : 0 < R) {f P : E → ℝ}
    (hodd : ∀ x, f (planeAxisReflection x) = -f x)
    (hP : IsH01Poisson (ball (0 : E) R) f P)
    (hPC : ContinuousOn P (closedBall (0 : E) R)) :
    ∀ x ∈ closedBall (0 : E) R, P (planeAxisReflection x) = -P x := by
  have hc : closure (ball (0 : E) R) = closedBall (0 : E) R :=
    closure_ball (0 : E) hR.ne'
  have h := dirichlet_odd_of_reflection isOpen_ball isBounded_ball
    planeAxisReflection (fun x => planeAxisReflection_mem_ball x R) hodd hP
    (by simpa only [hc] using hPC)
  simpa only [hc] using h

/-- The same actual solution vanishes on the diameter fixed by the reflection. -/
theorem disk_dirichlet_zero_on_axis
    {R : ℝ} (hR : 0 < R) {f P : E → ℝ}
    (hodd : ∀ x, f (planeAxisReflection x) = -f x)
    (hP : IsH01Poisson (ball (0 : E) R) f P)
    (hPC : ContinuousOn P (closedBall (0 : E) R)) :
    ∀ x ∈ closedBall (0 : E) R, x 1 = 0 → P x = 0 := by
  intro x hx haxis
  have h := disk_dirichlet_odd_of_plane_reflection hR hodd hP hPC x hx
  rw [(planeAxisReflection_fixed_iff x).2 haxis] at h
  linarith

/-- For a complex-plane forcing pulled back by `planeComplex`, literal complex
oddness is sufficient; no reflection identity for the solution is assumed. -/
theorem disk_dirichlet_odd_of_complex_forcing
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ} {P : E → ℝ}
    (hodd : ∀ z, f (Complex.conjLIE z) = -f z)
    (hP : IsH01Poisson (ball (0 : E) R) (f ∘ planeComplex) P)
    (hPC : ContinuousOn P (closedBall (0 : E) R)) :
    (∀ x ∈ closedBall (0 : E) R, P (planeAxisReflection x) = -P x) ∧
      (∀ x ∈ closedBall (0 : E) R, x 1 = 0 → P x = 0) := by
  have ho : ∀ x, (f ∘ planeComplex) (planeAxisReflection x) =
      -(f ∘ planeComplex) x := by
    intro x
    simpa only [Function.comp_apply, planeComplex_planeAxisReflection] using
      hodd (planeComplex x)
  exact ⟨disk_dirichlet_odd_of_plane_reflection hR ho hP hPC,
    disk_dirichlet_zero_on_axis hR ho hP hPC⟩

end RadialPower.SharpSchauder
