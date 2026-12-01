import PaperC2BarrierPatch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The barrier and an interior ball whose radius is proportional to height give
a uniform gradient bound. The constant is selected before u, epsilon, or the
point's distance to the boundary. No boundary-gradient hypothesis is used. -/
theorem uniform_gradient_from_height_barrier {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : E → ℝ), ContDiff ℝ 2 ρ →
      (∀ x y, |ρ x-ρ y| ≤ L*dist x y) →
      ∀ (B : ℝ), 0 ≤ B → ∀ (z x : E),
      0 < ρ x → ρ x ≤ 1 → ρ x ≤ R/4 → dist x z=ρ x →
      (∀ y ∈ closure ({y : E | 0 < ρ y} ∩ ball z R), 2*(B+1)*ρ y ≤ 1) →
      (∀ y ∈ {y : E | 0 < ρ y} ∩ ball z R,
        1 ≤ (fderiv ℝ ρ y).hilbertSchmidtInner (fderiv ℝ ρ y)) →
      (∀ y ∈ {y : E | 0 < ρ y} ∩ ball z R, |Laplacian.laplacian ρ y| ≤ B) →
      ∀ (u : E → ℝ) (ε : ℝ), 0 ≤ ε →
      ContinuousOn u (closure ({y : E | 0 < ρ y} ∩ ball z R)) →
      (∀ y ∈ {y : E | 0 < ρ y} ∩ ball z R, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ {y : E | 0 < ρ y} ∩ ball z R, |Laplacian.laplacian u y| ≤ ε) →
      (∀ y ∈ closure ({y : E | 0 < ρ y} ∩ ball z R), |u y| ≤ ε) →
      (∀ y ∈ closure ({y : E | 0 < ρ y} ∩ ball z R), ρ y=0 → u y=0) →
      ‖fderiv ℝ u x‖ ≤ C*ε := by
  obtain ⟨C,hC,hest⟩ := RadialPower.NonlinearFixedPoint.actual_scaled_interior_gradient_bound
  let A : ℝ := 2*(1+4/R^2)+4/R^2+1
  have hA : 1 ≤ A := by
    dsimp [A]
    have hh : 0 ≤ 4/R^2 := by positivity
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  refine ⟨4*L*C*A,by positivity,?_⟩
  intro ρ hρ hLip B hB z x hx hx1 hxR hfoot hsmall hgrad hρΔ u ε hε hu hu2 hΔ hvalue hzero
  let r : ℝ := ρ x/(4*L)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrL : L*r=ρ x/4 := by dsimp [r]; field_simp
  have hrle : r ≤ ρ x/4 := by nlinarith [mul_le_mul_of_nonneg_right hL hr.le]
  let U : Set E := {y : E | 0 < ρ y} ∩ ball z R
  have hball : ball x (2*r) ⊆ U := by
    intro y hy
    have hyx : dist y x < 2*r := hy
    have hh := abs_le.mp (hLip y x)
    have hdist := mul_lt_mul_of_pos_left hyx hLpos
    have hpos : 0 < ρ y := by nlinarith
    have hdz := dist_triangle y x z
    rw [hfoot] at hdz
    exact ⟨hpos,show dist y z<R by nlinarith⟩
  have hb := graph_side_ball_barrier hρ hB hR hε hsmall hgrad hρΔ hu hu2 hΔ hvalue hzero
  have hlocal (y : E) (hy : y ∈ ball x r) :
      ρ y ≤ 2*ρ x ∧ ‖y-z‖ ≤ 2*ρ x := by
    have hyx : dist y x < r := hy
    have hh := (abs_le.mp (hLip y x)).2
    have hdist := mul_le_mul_of_nonneg_left hyx.le hLpos.le
    have hz := dist_triangle y x z
    rw [hfoot,dist_eq_norm y z] at hz
    constructor <;> nlinarith
  have hval : ∀ y ∈ ball x r, |u y| ≤ ε*ρ x*A := by
    intro y hy
    have hyU := hball ((ball_subset_ball (by linarith : r ≤ 2*r)) hy)
    have hh := hb y (subset_closure hyU)
    obtain ⟨hyρ,hyz⟩ := hlocal y hy
    have hsq : ‖y-z‖^2 ≤ 4*ρ x := by
      have hs := sq_le_sq₀ (norm_nonneg (y-z)) (by positivity : 0 ≤ 2*ρ x) |>.mpr hyz
      nlinarith
    have hq := div_le_div_of_nonneg_right hsq (sq_nonneg R)
    have hm := mul_le_mul_of_nonneg_left hyρ (by positivity : 0 ≤ 1+4/R^2)
    have hsum : (1+4/R^2)*ρ y+‖y-z‖^2/R^2 ≤ ρ x*A := by
      dsimp [A]
      have he : 4*ρ x/R^2=(4/R^2)*ρ x := by ring
      rw [he] at hq
      nlinarith
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum hε).trans_eq (by ring))
  have hscaled : ∀ y ∈ ball x r, r^2*|Laplacian.laplacian u y| ≤ ε*ρ x*A := by
    intro y hy
    have hyU := hball ((ball_subset_ball (by linarith : r ≤ 2*r)) hy)
    have hh := mul_le_mul_of_nonneg_left (hΔ y hyU) (sq_nonneg r)
    have hs : r^2 ≤ ρ x := by nlinarith
    have he := mul_le_mul_of_nonneg_right hs hε
    have ha := mul_le_mul_of_nonneg_left hA (mul_nonneg hε hx.le)
    nlinarith
  have hmain := hest u x r (ε*ρ x*A) hr (by positivity)
    (fun y hy => (hu2 y (hball hy)).contDiffWithinAt) hval hscaled
  have hg : r*‖fderiv ℝ u x‖ ≤ C*(ε*ρ x*A) := by linarith [abs_nonneg (u x)]
  have hrid : r*(4*L)=ρ x := by dsimp [r]; exact div_mul_cancel₀ _ (by positivity)
  have heq : C*(ε*ρ x*A)=r*((4*L*C*A)*ε) := by rw [←hrid]; ring
  rw [heq] at hg
  exact (mul_le_mul_iff_right₀ hr).mp (by simpa only [mul_comm r] using hg)

end PlanarArxiv.BoundaryBarrier
