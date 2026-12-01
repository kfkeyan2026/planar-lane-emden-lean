import ProjectionClassicalGreenRegularPart
import ProjectionPhysicalHolder
import ProjectionClassicalUniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The literal logarithmic kernel minus the proved canonical regular part.
No symmetry or differentiability in the pole is included in this definition. -/
def greenFunction {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x) (ξ : V) (hξ : ξ∈Ω) (x : V) : ℝ :=
  Real.log (1/‖x-ξ‖)/(2*Real.pi)-greenRegularPart hΩ hΩb hgraph ξ hξ x

theorem greenFunction_zero_boundary {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x) (ξ : V) (hξ : ξ∈Ω) :
    EqOn (greenFunction hΩ hΩb hgraph ξ hξ) (fun _=>0) (frontier Ω) := by
  intro x hx
  unfold greenFunction
  rw [(greenRegularPart_spec hΩ hΩb hgraph ξ hξ).2.2.1 hx,sub_self]

theorem greenFunction_contDiffWithinAt {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x) (ξ : V) (hξ : ξ∈Ω)
    {x : V} (hx : x∈closure Ω) (hne : x≠ξ) :
    ContDiffWithinAt ℝ 2 (greenFunction hΩ hΩb hgraph ξ hξ) (closure Ω) x := by
  unfold greenFunction
  have hs : x-ξ≠0 := sub_ne_zero.mpr hne
  have hn : ContDiffAt ℝ 2 (fun y : V=>‖y-ξ‖) x :=
    (contDiffAt_norm ℝ hs).comp x (contDiffAt_id.sub contDiffAt_const)
  have hl := (hn.log (norm_ne_zero_iff.mpr hs)).neg.div_const (2*Real.pi)
  have hh := (greenRegularPart_spec hΩ hΩb hgraph ξ hξ).1 x hx
  simpa only [greenFunction,one_div,Real.log_inv] using hl.contDiffWithinAt.sub hh

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge

def projectionLeadingU {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (H : Plane → ℝ) (x : Plane) : ℝ :=
  let L := p*concentrationRate κ+ell
  (amplitudeU p (κ*p) L/(κ*p))*(a.u ((Real.exp (-L))⁻¹*‖x-ξ‖)-tailC a+
    massA a*L-2*Real.pi*massA a*H x)

def projectionLeadingV {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (H : Plane → ℝ) (x : Plane) : ℝ :=
  let L := p*concentrationRate κ+ell
  (amplitudeV p (κ*p) L/p)*(a.v ((Real.exp (-L))⁻¹*‖x-ξ‖)-tailD a+
    massB a*L-2*Real.pi*massB a*H x)

/-- Exact algebra with the genuine logarithmic radial remainder. -/
theorem radial_leading_green_remainder (f : ℝ → ℝ) (b c L t H : ℝ)
    {r : ℝ} (hr : 0<r) :
    t*(f ((Real.exp (-L))⁻¹*r)-c+b*L-2*Real.pi*b*H)-
      (2*Real.pi*t*b)*(Real.log (1/r)/(2*Real.pi)-H)=
      t*logTailRemainder f b c (r/Real.exp (-L)) := by
  have hl : Real.log (r/Real.exp (-L))=Real.log r+L := by
    rw [Real.log_div hr.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  rw [← div_eq_inv_mul]
  simp only [logTailRemainder,hl,one_div,Real.log_inv]
  field_simp [Real.pi_ne_zero]
  ring

/-- Away from the actual center, the manuscript leading terms minus the
canonical Green terms are exactly the actual physical radial remainders. -/
theorem projection_leading_green_exact {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {p κ s : ℝ} (a : PowerSolution p (κ*p) s) (ell : ℝ) (ξ : Plane) (hξ : ξ∈Ω)
    {x : Plane} (hx : x≠ξ) :
    let L := p*concentrationRate κ+ell
    let H := greenRegularPart hΩ hΩb hgraph ξ hξ
    let G := greenFunction hΩ hΩb hgraph ξ hξ
    projectionLeadingU a ell ξ H x-
      (2*Real.pi*amplitudeU p (κ*p) L*massA a/(κ*p))*G x=physicalRemainderU a ell ξ x ∧
    projectionLeadingV a ell ξ H x-
      (2*Real.pi*amplitudeV p (κ*p) L*massB a/p)*G x=physicalRemainderV a ell ξ x := by
  have hn : 0<‖x-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  constructor
  · simpa only [projectionLeadingU,greenFunction,physicalRemainderU,
      div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      radial_leading_green_remainder a.u (massA a) (tailC a) (p*concentrationRate κ+ell)
        (amplitudeU p (κ*p) (p*concentrationRate κ+ell)/(κ*p))
        (greenRegularPart hΩ hΩb hgraph ξ hξ x) hn
  · simpa only [projectionLeadingV,greenFunction,physicalRemainderV,
      div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      radial_leading_green_remainder a.v (massB a) (tailD a) (p*concentrationRate κ+ell)
        (amplitudeV p (κ*p) (p*concentrationRate κ+ell)/p)
        (greenRegularPart hΩ hΩb hgraph ξ hξ x) hn

end RadialPower.ProjectionCell
