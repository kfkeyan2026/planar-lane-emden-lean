import PaperC2Barrier
import PlaneLogBarrier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

def patchBarrier (ρ : E → ℝ) (B R : ℝ) (z x : E) : ℝ :=
  (1+4/R^2)*quadraticHeight ρ (B+1) x+‖x-z‖^2/R^2

theorem patchBarrier_contDiff {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (B R : ℝ) (z : E) : ContDiff ℝ 2 (patchBarrier ρ B R z) := by
  exact (contDiff_const.mul (hρ.sub (contDiff_const.mul (hρ.pow 2)))).add
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)

theorem patchBarrier_laplacian {ρ : E → ℝ} {B R : ℝ} {z x : E}
    (hρ : ContDiffAt ℝ 2 ρ x) :
    -Laplacian.laplacian (patchBarrier ρ B R z) x =
      (1+4/R^2)*(-Laplacian.laplacian (quadraticHeight ρ (B+1)) x)-4/R^2 := by
  have hq : ContDiffAt ℝ 2 (quadraticHeight ρ (B+1)) x := hρ.sub (contDiffAt_const.mul (hρ.pow 2))
  have hd : ContDiffAt ℝ 2 (fun y : E => ‖y-z‖^2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hΔd : Laplacian.laplacian (fun y : E => ‖y-z‖^2) x=4 := by
    exact (PlaneLiouville.laplacian_translate (fun y : E => ‖y‖^2) z x).trans
      (RadialLaplacian.laplacian_norm_sq_plane (x-z))
  have hm := laplacian_smul (1+4/R^2 : ℝ) hq
  simp only [Pi.smul_def,smul_eq_mul] at hm
  have hn : Laplacian.laplacian (fun y : E => ‖y-z‖^2/R^2) x=4/R^2 := by
    have hh := laplacian_smul (R^2)⁻¹ hd
    simpa only [Pi.smul_def,smul_eq_mul,hΔd,div_eq_mul_inv,mul_comm] using hh
  have hfirst : ContDiffAt ℝ 2 (fun y : E => (1+4/R^2)*quadraticHeight ρ (B+1) y) x :=
    contDiffAt_const.mul hq
  have hsum := hfirst.laplacian_add (hd.div_const (R^2))
  change Laplacian.laplacian (patchBarrier ρ B R z) x = _ at hsum
  rw [hsum,hm,hn]
  ring

theorem patchBarrier_supersolution {ρ : E → ℝ} {B R : ℝ} {z x : E}
    (hB : 0 ≤ B) (hρ : ContDiffAt ℝ 2 ρ x)
    (hheight : 0 ≤ ρ x) (hsmall : 2*(B+1)*ρ x ≤ 1)
    (hgrad : 1 ≤ (fderiv ℝ ρ x).hilbertSchmidtInner (fderiv ℝ ρ x))
    (hΔ : |Laplacian.laplacian ρ x| ≤ B) :
    1 ≤ -Laplacian.laplacian (patchBarrier ρ B R z) x := by
  rw [patchBarrier_laplacian hρ]
  have hq := quadraticHeight_supersolution hB hρ hheight hsmall hgrad hΔ
  have hc : 0 ≤ 1+4/R^2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hq hc
  linarith

theorem patchBarrier_bounds {ρ : E → ℝ} {B R : ℝ} {z x : E}
    (hB : 0 ≤ B) (hheight : 0 ≤ ρ x) (hsmall : 2*(B+1)*ρ x ≤ 1) :
    0 ≤ patchBarrier ρ B R z x ∧
      patchBarrier ρ B R z x ≤ (1+4/R^2)*ρ x+‖x-z‖^2/R^2 := by
  have hq := quadraticHeight_bounds (by linarith : 0 < B+1) hheight hsmall
  constructor
  · exact add_nonneg (mul_nonneg (by positivity) hq.1) (by positivity)
  · change (1+4/R^2)*quadraticHeight ρ (B+1) x+‖x-z‖^2/R^2 ≤ _
    exact add_le_add (mul_le_mul_of_nonneg_left hq.2 (by positivity : 0 ≤ 1+4/R^2)) le_rfl

/-- Local comparison on the literal graph-side ball. The artificial sphere
is controlled by a value bound, and the true boundary by zero Dirichlet data. -/
theorem graph_side_ball_barrier {ρ u : E → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {B R ε : ℝ} {z : E} (hB : 0 ≤ B) (hR : 0 < R) (hε : 0 ≤ ε)
    (hsmall : ∀ x ∈ closure ({x : E | 0 < ρ x} ∩ ball z R), 2*(B+1)*ρ x ≤ 1)
    (hgrad : ∀ x ∈ {x : E | 0 < ρ x} ∩ ball z R,
      1 ≤ (fderiv ℝ ρ x).hilbertSchmidtInner (fderiv ℝ ρ x))
    (hρΔ : ∀ x ∈ {x : E | 0 < ρ x} ∩ ball z R, |Laplacian.laplacian ρ x| ≤ B)
    (hu : ContinuousOn u (closure ({x : E | 0 < ρ x} ∩ ball z R)))
    (hu2 : ∀ x ∈ {x : E | 0 < ρ x} ∩ ball z R, ContDiffAt ℝ 2 u x)
    (hΔ : ∀ x ∈ {x : E | 0 < ρ x} ∩ ball z R, |Laplacian.laplacian u x| ≤ ε)
    (hvalue : ∀ x ∈ closure ({x : E | 0 < ρ x} ∩ ball z R), |u x| ≤ ε)
    (hzero : ∀ x ∈ closure ({x : E | 0 < ρ x} ∩ ball z R), ρ x=0 → u x=0) :
    ∀ x ∈ closure ({x : E | 0 < ρ x} ∩ ball z R),
      |u x| ≤ ε*((1+4/R^2)*ρ x+‖x-z‖^2/R^2) := by
  let U : Set E := {x : E | 0 < ρ x} ∩ ball z R
  have hU : IsOpen U := (isOpen_lt continuous_const hρ.continuous).inter isOpen_ball
  have hcl (x : E) (hx : x ∈ closure U) : 0 ≤ ρ x ∧ ‖x-z‖ ≤ R := by
    constructor
    · exact closure_minimal (s := U) (fun y hy => (show 0 < ρ y from hy.1).le)
        (isClosed_le continuous_const hρ.continuous) hx
    · have hh : x ∈ closure (ball z R) := closure_mono inter_subset_right hx
      rw [closure_ball z hR.ne'] at hh
      exact mem_closedBall.mp hh
  have hcompact : IsCompact (closure U) := (isCompact_closedBall z R).of_isClosed_subset
    isClosed_closure (fun x hx => (hcl x hx).2)
  have hb := abs_le_supersolution hU hcompact hε hu
    (patchBarrier_contDiff hρ B R z).continuous.continuousOn hu2
    (fun _ _ => (patchBarrier_contDiff hρ B R z).contDiffAt) hΔ
    (fun x hx => patchBarrier_supersolution hB hρ.contDiffAt hx.1.le
      (hsmall x (subset_closure hx)) (hgrad x hx) (hρΔ x hx)) (by
        intro x hx
        have hxc := hcl x hx.1
        have hw := patchBarrier_bounds (z := z) (R := R) hB hxc.1 (hsmall x hx.1)
        by_cases hz : ρ x=0
        · rw [hzero x hx.1 hz,abs_zero]
          exact mul_nonneg hε hw.1
        · have hp : 0 < ρ x := lt_of_le_of_ne hxc.1 (Ne.symm hz)
          have hn : ‖x-z‖=R := by
            apply le_antisymm hxc.2
            by_contra hh
            have hmem : x ∈ U := ⟨hp,lt_of_not_ge hh⟩
            exact hx.2 (hU.interior_eq.symm ▸ hmem)
          have hge : 1 ≤ patchBarrier ρ B R z x := by
            dsimp [patchBarrier]
            rw [hn,div_self (pow_ne_zero 2 hR.ne')]
            have hh := (quadraticHeight_bounds (by linarith : 0 < B+1) hxc.1 (hsmall x hx.1)).1
            have hm := mul_nonneg (by positivity : 0 ≤ 1+4/R^2) hh
            linarith
          exact (hvalue x hx.1).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge hε))
  intro x hx
  exact (hb x hx).trans (mul_le_mul_of_nonneg_left
    (patchBarrier_bounds hB (hcl x hx).1 (hsmall x hx)).2 hε)

end PlanarArxiv.BoundaryBarrier
