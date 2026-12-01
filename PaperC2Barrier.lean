import NonlinearScaledGradient
import RadialLaplacian
import NormalizedBoundaryGraphGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

def quadraticHeight (ρ : E → ℝ) (b : ℝ) (x : E) : ℝ := ρ x-b*(ρ x)^2

theorem quadraticHeight_bounds {ρ : E → ℝ} {b : ℝ} {x : E}
    (hb : 0 < b) (hρ : 0 ≤ ρ x) (hsmall : 2*b*ρ x ≤ 1) :
    0 ≤ quadraticHeight ρ b x ∧ quadraticHeight ρ b x ≤ ρ x := by
  have hs := mul_le_mul_of_nonneg_right hsmall hρ
  dsimp [quadraticHeight]
  constructor <;> nlinarith [sq_nonneg (ρ x)]

theorem quadraticHeight_laplacian {ρ : E → ℝ} {b : ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ x) :
    -Laplacian.laplacian (quadraticHeight ρ b) x =
      2*b*(fderiv ℝ ρ x).hilbertSchmidtInner (fderiv ℝ ρ x) -
        (1-2*b*ρ x)*Laplacian.laplacian ρ x := by
  have hs : Laplacian.laplacian (fun y => (ρ y)^2) x =
      2*(ρ x*Laplacian.laplacian ρ x)+
        2*(fderiv ℝ ρ x).hilbertSchmidtInner (fderiv ℝ ρ x) := by
    simpa only [Real.norm_eq_abs,sq_abs,RCLike.inner_apply,conj_trivial,mul_comm] using hρ.laplacian_norm_sq
  change -Laplacian.laplacian (ρ-(fun y => b*(ρ y)^2)) x = _
  rw [hρ.laplacian_sub (contDiffAt_const.mul (hρ.pow 2))]
  have hm := laplacian_smul b (hρ.pow 2)
  change Laplacian.laplacian (fun y => b*(ρ y)^2) x = b*Laplacian.laplacian (fun y => (ρ y)^2) x at hm
  rw [hm,hs]
  ring

theorem quadraticHeight_supersolution {ρ : E → ℝ} {B : ℝ} {x : E}
    (hB : 0 ≤ B) (hρ : ContDiffAt ℝ 2 ρ x)
    (hheight : 0 ≤ ρ x) (hsmall : 2*(B+1)*ρ x ≤ 1)
    (hgrad : 1 ≤ (fderiv ℝ ρ x).hilbertSchmidtInner (fderiv ℝ ρ x))
    (hΔ : |Laplacian.laplacian ρ x| ≤ B) :
    1 ≤ -Laplacian.laplacian (quadraticHeight ρ (B+1)) x := by
  rw [quadraticHeight_laplacian hρ]
  have hfactor : 0 ≤ 1-2*(B+1)*ρ x := by linarith
  have hfactor' : 1-2*(B+1)*ρ x ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hΔ).2 hfactor
  have hm' := mul_le_mul_of_nonneg_right hfactor' hB
  have hg := mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ 2*(B+1))
  nlinarith

/-- Two scalar maximum principles control the absolute value of an actual
Poisson function by any true supersolution. Only interior C2 is required. -/
theorem abs_le_supersolution {Ω : Set E} (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) {u W : E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ContinuousOn u (closure Ω)) (hW : ContinuousOn W (closure Ω))
    (hu2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hW2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 W x)
    (hΔ : ∀ x ∈ Ω, |Laplacian.laplacian u x| ≤ ε)
    (hbar : ∀ x ∈ Ω, 1 ≤ -Laplacian.laplacian W x)
    (hb : ∀ x ∈ frontier Ω, |u x| ≤ ε*W x) :
    ∀ x ∈ closure Ω, |u x| ≤ ε*W x := by
  have hone (v : E → ℝ) (hv : ContinuousOn v (closure Ω))
      (hv2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
      (hvΔ : ∀ x ∈ Ω, -ε ≤ Laplacian.laplacian v x)
      (hvb : ∀ x ∈ frontier Ω, v x ≤ ε*W x) :
      ∀ x ∈ closure Ω, v x ≤ ε*W x := by
    have hm := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
      (f := fun x => v x-ε*W x) (C := 0) hcompact
      (hv.sub (continuousOn_const.mul hW)).upperSemicontinuousOn
      (fun x hx => (hv2 x (hΩ.interior_eq ▸ hx)).sub
        (contDiffAt_const.mul (hW2 x (hΩ.interior_eq ▸ hx))))
      (by
        intro x hx
        have hx' : x ∈ Ω := hΩ.interior_eq ▸ hx
        have hmul : ContDiffAt ℝ 2 (fun y => ε*W y) x := contDiffAt_const.mul (hW2 x hx')
        have hl := (hv2 x hx').laplacian_sub hmul
        have hs := laplacian_smul ε (hW2 x hx')
        change Laplacian.laplacian (fun y => ε*W y) x=ε*Laplacian.laplacian W x at hs
        change 0 ≤ Laplacian.laplacian (v-(fun y => ε*W y)) x
        rw [hl,hs]
        have hh := mul_le_mul_of_nonneg_left (hbar x hx') hε
        linarith [hvΔ x hx'])
      (fun x hx => sub_nonpos.mpr (hvb x hx))
    intro x hx
    exact sub_nonpos.mp (hm x hx)
  have hp := hone u hu hu2 (fun x hx => (abs_le.mp (hΔ x hx)).1)
    (fun x hx => (le_abs_self (u x)).trans (hb x hx))
  have hn := hone (-u) hu.neg (fun x hx => (hu2 x hx).neg) (by
    intro x hx
    rw [laplacian_neg]
    exact neg_le_neg (abs_le.mp (hΔ x hx)).2)
    (fun x hx => (neg_le_abs (u x)).trans (hb x hx))
  intro x hx
  exact abs_le.mpr ⟨by have hh := hn x hx; change -u x ≤ ε*W x at hh; linarith,hp x hx⟩

end PlanarArxiv.BoundaryBarrier
