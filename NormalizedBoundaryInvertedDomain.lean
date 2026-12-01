import NormalizedBoundaryDefiningFunction
import Mathlib.Geometry.Euclidean.Inversion.Calculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace EuclideanGeometry
open scoped Topology ContDiff
namespace PlanarPDE.NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

def centeredKelvinForward (c : V) (R : ℝ) (x : V) : V := inversion 0 R (x-c)
def centeredKelvinBackward (c : V) (R : ℝ) (y : V) : V := c+inversion 0 R y
def centeredKelvinDomain (Ω : Set V) (c : V) (R : ℝ) : Set V :=
  centeredKelvinForward c R '' Ω

theorem centeredKelvin_backward_forward (c : V) {R : ℝ} (hR : R ≠ 0) (x : V) :
    centeredKelvinBackward c R (centeredKelvinForward c R x)=x := by
  simp [centeredKelvinBackward,centeredKelvinForward,inversion_inversion _ hR]

theorem centeredKelvin_forward_backward (c : V) {R : ℝ} (hR : R ≠ 0) (y : V) :
    centeredKelvinForward c R (centeredKelvinBackward c R y)=y := by
  simp [centeredKelvinBackward,centeredKelvinForward,inversion_inversion _ hR]

theorem centeredKelvinDomain_eq_preimage (Ω : Set V) (c : V) {R : ℝ} (hR : R ≠ 0) :
    centeredKelvinDomain Ω c R=centeredKelvinBackward c R ⁻¹' Ω := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [mem_preimage,centeredKelvin_backward_forward c hR] using hx
  · intro hy
    exact ⟨_,hy,centeredKelvin_forward_backward c hR y⟩

theorem centeredKelvinForward_continuousAt (c : V) (R : ℝ) {x : V} (hx : x≠c) :
    ContinuousAt (centeredKelvinForward c R) x :=
  continuousAt_const.inversion continuousAt_const (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr hx)

theorem centeredKelvinBackward_continuousAt (c : V) (R : ℝ) {y : V} (hy : y≠0) :
    ContinuousAt (centeredKelvinBackward c R) y :=
  continuousAt_const.add (continuousAt_const.inversion continuousAt_const continuousAt_id hy)

theorem centeredKelvinDomain_isOpen {Ω : Set V} (hΩ : IsOpen Ω) {c : V}
    (hc : c∉Ω) {R : ℝ} (hR : R≠0) : IsOpen (centeredKelvinDomain Ω c R) := by
  rw [centeredKelvinDomain_eq_preimage Ω c hR]
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hne : y≠0 := by
    intro he
    apply hc
    simpa [he,centeredKelvinBackward] using hy
  exact (centeredKelvinBackward_continuousAt c R hne) (hΩ.mem_nhds hy)

theorem centeredKelvin_closure {Ω : Set V} (hK : IsCompact (closure Ω))
    {c : V} (hc : c∉closure Ω) (R : ℝ) :
    closure (centeredKelvinDomain Ω c R)=centeredKelvinForward c R '' closure Ω := by
  have hcont : ContinuousOn (centeredKelvinForward c R) (closure Ω) := by
    intro x hx
    exact (centeredKelvinForward_continuousAt c R (by intro he; exact hc (he ▸ hx))).continuousWithinAt
  have hcompact := hK.image_of_continuousOn hcont
  apply subset_antisymm
  · exact closure_minimal (image_mono subset_closure) hcompact.isClosed
  · exact hcont.image_closure

/-- The full inverted domain has compact closure away from zero. A genuine
strict exterior ball becomes a unique contact with a containing sphere. -/
theorem strict_exterior_ball_inverted_geometry {Ω : Set V}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) {x c : V}
    (hx : x∈closure Ω) (hR : 0<dist x c)
    (hstrict : ∀z∈closure Ω,z≠x → dist x c<dist z c) :
    let R := dist x c
    let A := centeredKelvinDomain Ω c R
    let x₀ := x-c
    IsOpen A ∧ IsCompact (closure A) ∧ 0∉closure A ∧
      x₀∈closure A ∧ ‖x₀‖=R ∧ closure A⊆closedBall 0 R ∧
      (∀y∈closure A,y≠x₀ → ‖y‖<R) := by
  dsimp only
  let R := dist x c
  have hc : c∉closure Ω := by
    intro hc
    have hcx : c≠x := (dist_pos.mp hR).symm
    have hh := hstrict c hc hcx
    rw [dist_self] at hh
    linarith
  have hcl := centeredKelvin_closure hK hc R
  have hcont : ContinuousOn (centeredKelvinForward c R) (closure Ω) := by
    intro z hz
    exact (centeredKelvinForward_continuousAt c R (by intro he; exact hc (he ▸ hz))).continuousWithinAt
  have hnorm (z : V) : ‖centeredKelvinForward c R z‖=R^2/dist z c := by
    simpa only [dist_zero_right,dist_eq_norm,sub_zero,centeredKelvinForward] using
      dist_inversion_center (0 : V) (z-c) R
  have hcontact : centeredKelvinForward c R x=x-c := by
    change inversion 0 (dist x c) (x-c)=x-c
    simpa only [dist_eq_norm,sub_zero] using inversion_dist_center (0 : V) (x-c)
  have hnormx : ‖x-c‖=R := (dist_eq_norm x c).symm
  refine ⟨centeredKelvinDomain_isOpen hΩ (fun hz=>hc (subset_closure hz)) hR.ne',?_,?_,?_,hnormx,?_,?_⟩
  · rw [hcl]
    exact hK.image_of_continuousOn hcont
  · rw [hcl]
    rintro ⟨z,hz,hzero⟩
    have he : z=c := by
      have hh := (inversion_eq_center hR.ne').mp hzero
      exact sub_eq_zero.mp hh
    exact hc (he ▸ hz)
  · rw [hcl]
    exact ⟨x,hx,hcontact⟩
  · rw [hcl]
    rintro _ ⟨z,hz,rfl⟩
    have hpos : 0<dist z c := dist_pos.mpr (by intro he; exact hc (he ▸ hz))
    have hle : R≤dist z c := by
      by_cases he : z=x
      · exact he ▸ le_rfl
      · exact (hstrict z hz he).le
    simp only [mem_closedBall,dist_zero_right]
    rw [hnorm]
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  · rw [hcl]
    rintro _ ⟨z,hz,rfl⟩ hne
    have hzneq : z≠x := by intro he; exact hne (he ▸ hcontact)
    have hlt := hstrict z hz hzneq
    have hpos : 0<dist z c := hR.trans hlt
    rw [hnorm]
    apply (div_lt_iff₀ hpos).mpr
    nlinarith

end PlanarPDE.NormalizedBoundary
