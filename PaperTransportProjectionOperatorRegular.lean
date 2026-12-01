import PaperConstructionMatchedCells
import MatchingCoefficientJets
import PaperTransportExteriorGreen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary

open Matching Geometric ProjectionCell MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

def projectionRegularU {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (z : (Fin n → E) → Fin n → ℝ × ℝ) (j : Fin n)
    (q : (Fin n → E) × E) : ℝ :=
  let L := p * concentrationRate κ + (z q.1 j).1
  let c := shiftedCoefficient p κ (z q.1 j).2
  (amplitudeU p (κ * p) L / (κ * p)) *
    (-(κ * p) - c.2.1 + c.1.1 * L -
      2 * Real.pi * c.1.1 * regularPartJoint hΩ hb hgraph (q.2, q.1 j))

def projectionRegularV {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (z : (Fin n → E) → Fin n → ℝ × ℝ) (j : Fin n)
    (q : (Fin n → E) × E) : ℝ :=
  let L := p * concentrationRate κ + (z q.1 j).1
  let c := shiftedCoefficient p κ (z q.1 j).2
  (amplitudeV p (κ * p) L / p) *
    (-p - c.2.2 + c.1.2 * L -
      2 * Real.pi * c.1.2 * regularPartJoint hΩ hb hgraph (q.2, q.1 j))

theorem projectionRegular_differentiableAt {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (z : (Fin n → E) → Fin n → ℝ × ℝ) (ξ : Fin n → E)
    (hz : DifferentiableAt ℝ z ξ) (j : Fin n) (x : E)
    (hx : x ∈ Ω) (hξ : ξ j ∈ Ω)
    (hc : ContDiffAt ℝ 1 (shiftedCoefficient p κ) (z ξ j).2) :
    DifferentiableAt ℝ (projectionRegularU hΩ hb hgraph p κ z j) (ξ, x) ∧
    DifferentiableAt ℝ (projectionRegularV hΩ hb hgraph p κ z j) (ξ, x) := by
  have hzq : DifferentiableAt ℝ (fun q : (Fin n → E) × E => z q.1) (ξ, x) :=
    hz.comp (ξ, x) differentiableAt_fst
  have hzj : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E => z q.1 j) (ξ, x) :=
    differentiableAt_pi.mp hzq j
  have hL : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        p * concentrationRate κ + (z q.1 j).1) (ξ, x) :=
    hzj.fst.const_add (p * concentrationRate κ)
  have hcoef : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        shiftedCoefficient p κ (z q.1 j).2) (ξ, x) :=
    DifferentiableAt.comp
      (f := fun q : (Fin n → E) × E => (z q.1 j).2)
      (g := shiftedCoefficient p κ)
      (ξ, x) (hc.differentiableAt (by norm_num)) hzj.snd
  have heval : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E => q.1 j) (ξ, x) :=
    differentiableAt_pi.mp
      (show DifferentiableAt ℝ
        (fun q : (Fin n → E) × E => q.1) (ξ, x) from
          differentiableAt_fst) j
  have hj :=
    (((regularPartJoint_contDiffOn_one hΩ hb hgraph)
      (x, ξ j) ⟨hx, hξ⟩).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hx, hξ⟩)).differentiableAt (by norm_num)
  have hreg : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        regularPartJoint hΩ hb hgraph (q.2, q.1 j)) (ξ, x) :=
    hj.comp (ξ, x) (differentiableAt_snd.prodMk heval)
  have hAU : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        amplitudeU p (κ * p)
          (p * concentrationRate κ + (z q.1 j).1)) (ξ, x) := by
    unfold amplitudeU
    simpa only [div_eq_mul_inv] using
      ((((hL.const_mul (2 * (p + 1))).sub_const
        (p * Real.log p)).sub_const (Real.log (κ * p))).mul_const
        (p * (κ * p) - 1)⁻¹).exp
  have hAV : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        amplitudeV p (κ * p)
          (p * concentrationRate κ + (z q.1 j).1)) (ξ, x) := by
    unfold amplitudeV
    simpa only [div_eq_mul_inv] using
      ((((hL.const_mul (2 * (κ * p + 1))).sub_const
        (κ * p * Real.log (κ * p))).sub_const (Real.log p)).mul_const
        (p * (κ * p) - 1)⁻¹).exp
  have hAUdiv : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        amplitudeU p (κ * p)
          (p * concentrationRate κ + (z q.1 j).1) / (κ * p)) (ξ, x) := by
    simpa only [div_eq_mul_inv] using hAU.mul_const (κ * p)⁻¹
  have hAVdiv : DifferentiableAt ℝ
      (fun q : (Fin n → E) × E =>
        amplitudeV p (κ * p)
          (p * concentrationRate κ + (z q.1 j).1) / p) (ξ, x) := by
    simpa only [div_eq_mul_inv] using hAV.mul_const p⁻¹
  constructor
  · unfold projectionRegularU
    exact
      hAUdiv.mul
        (((hcoef.snd.fst.const_sub (-(κ * p))).add
          (hcoef.fst.fst.mul hL)).sub
          ((hcoef.fst.fst.const_mul (2 * Real.pi)).mul hreg))
  · unfold projectionRegularV
    exact
      hAVdiv.mul
        (((hcoef.snd.snd.const_sub (-p)).add
          (hcoef.fst.snd.mul hL)).sub
          ((hcoef.fst.snd.const_mul (2 * Real.pi)).mul hreg))

theorem matched_projection_regular_identity {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ * p)
    (z : (Fin n → E) → Fin n → ℝ × ℝ) (ξ : Fin n → E)
    (RU RV : Fin n → E → ℝ) (j : Fin n) (x : E) :
    matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x =
      matchedCellU p κ hp hq ξ (z ξ) j x +
        projectionRegularU hΩ hb hgraph p κ z j (ξ, x) - RU j x ∧
    matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x =
      matchedCellV p κ hp hq ξ (z ξ) j x +
        projectionRegularV hΩ hb hgraph p κ z j (ξ, x) - RV j x := by
  simp only [projectionRegularU, projectionRegularV,
    shiftedCoefficient_eq_actual p κ (z ξ j).2 hp hq]
  dsimp [matchedProjectionU, matchedProjectionV, projectionLeadingU,
    projectionLeadingV, matchedCellU, matchedCellV, matchedProfile]
  constructor <;> ring

theorem differentiable_same_velocity_curve
    {A B F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : A × B → F) (a v : A) (x w : B)
    (hf : DifferentiableAt ℝ f (a, x))
    (X : ℝ → B) (hX : HasDerivAt X w 0) (hX0 : X 0 = x) :
    HasDerivAt (fun t : ℝ => f (a + t • v, X t))
      (deriv (fun t : ℝ => f (a + t • v, x + t • w)) 0) 0 := by
  have ha : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa only [zero_smul, add_zero, one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hb : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa only [zero_smul, add_zero, one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hcurve : HasDerivAt (fun t : ℝ => f (a + t • v, X t))
      (fderiv ℝ f (a, x) (v, w)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha.prodMk hX)
      (by simp [hX0])
  have hstraight : HasDerivAt
      (fun t : ℝ => f (a + t • v, x + t • w))
      (fderiv ℝ f (a, x) (v, w)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha.prodMk hb)
      (by simp)
  rw [hstraight.deriv]
  exact hcurve

end PlanarArxiv.Construction
