import PaperBoundaryGradient
import PaperC2BarrierHeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed original C2 graph with bounded slope supplies a genuine quantitative
boundary gradient estimate from value/source bounds and zero Dirichlet data.
All constants are fixed before the function and source-bound parameter. -/
theorem C2_graph_uniform_boundary_gradient {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχ0 : χ 0=0) (hslope : ∀ t, |deriv χ t| ≤ 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ R₀ ∧ 0 < C ∧ ∀ (u : E → ℝ) (ε : ℝ), 0 ≤ ε →
      ContinuousOn u (closure ({y : E | 0 < graphHeight χ y} ∩ ball 0 R₀)) →
      (∀ y ∈ {y : E | 0 < graphHeight χ y} ∩ ball 0 R₀, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ {y : E | 0 < graphHeight χ y} ∩ ball 0 R₀, |Laplacian.laplacian u y| ≤ ε) →
      (∀ y ∈ closure ({y : E | 0 < graphHeight χ y} ∩ ball 0 R₀), |u y| ≤ ε) →
      (∀ y ∈ ball (0 : E) R₀, graphHeight χ y=0 → u y=0) →
      ∀ x ∈ {y : E | 0 < graphHeight χ y} ∩ ball 0 r, ‖fderiv ℝ u x‖ ≤ C*ε := by
  let ρ := graphHeight χ
  have hρ := graphHeight_contDiff hχ
  have hLip := graphHeight_lipschitz hχ hslope
  have hρ0 : ρ 0=0 := by simp [ρ,graphHeight,hχ0]
  have hheight (y : E) : |ρ y| ≤ 2*‖y‖ := by
    have hh : |ρ y-ρ 0| ≤ 2*dist y 0 := hLip y 0
    simpa only [hρ0,sub_zero,dist_zero_right] using hh
  obtain ⟨B,hB,hBbound⟩ := graphHeight_local_laplacian_bound hχ
  let R := min (min (1/4 : ℝ) (R₀/4)) (1/(16*(B+1)))
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hRR₀ : R ≤ R₀/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hRB : R ≤ 1/(16*(B+1)) := min_le_right _ _
  have hRB' : 16*(B+1)*R ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16*(B+1))).mp hRB
    nlinarith
  obtain ⟨C,hC,hest⟩ := uniform_gradient_from_height_barrier hR (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨R/16,C,by positivity,by linarith,hC,?_⟩
  intro u ε hε hu hu2 hΔ hvalue hzero x hx
  have hxpos : 0 < ρ x := hx.1
  have hxnorm : ‖x‖ < R/16 := by simpa only [mem_ball,dist_zero_right] using hx.2
  have hxρ : ρ x ≤ 2*‖x‖ := (le_abs_self _).trans (hheight x)
  let z := graphFoot χ x
  have hfoot : dist x z=ρ x := by
    have hh : dist x z=|ρ x| := graphFoot_distance χ x
    simpa only [abs_of_pos hxpos] using hh
  have hznorm : ‖z‖ ≤ ρ x+‖x‖ := by
    have hh := dist_triangle z x 0
    simpa only [dist_zero_right,dist_comm z x,hfoot] using hh
  let U : Set E := {y : E | 0 < ρ y} ∩ ball z R
  let V : Set E := {y : E | 0 < ρ y} ∩ ball 0 R₀
  have hclbounds (y : E) (hy : y ∈ closure U) :
      ‖y‖ ≤ 2*R ∧ y ∈ ball (0 : E) R₀ := by
    have hdist : dist y z ≤ R := by
      have hh := closure_mono (show U ⊆ ball z R from inter_subset_right) hy
      rw [closure_ball z hR.ne'] at hh
      exact hh
    have htri := dist_triangle y z 0
    simp only [dist_zero_right] at htri
    constructor
    · nlinarith
    · change dist y 0 < R₀
      rw [dist_zero_right]
      nlinarith
  have hsubcl : closure U ⊆ closure V := by
    intro y hy
    have hh : y ∈ ball (0 : E) R₀ ∩ closure {y : E | 0 < ρ y} :=
      ⟨(hclbounds y hy).2,closure_mono inter_subset_left hy⟩
    have ht := isOpen_ball.inter_closure hh
    simpa only [V,inter_comm] using ht
  have hsub : U ⊆ V := by
    intro y hy
    exact ⟨hy.1,(hclbounds y (subset_closure hy)).2⟩
  apply hest ρ hρ hLip B hB z x hxpos (by nlinarith) (by nlinarith) hfoot
  · intro y hy
    have hbound := (hclbounds y hy).1
    have hρb := (le_abs_self (ρ y)).trans (hheight y)
    have hm := mul_le_mul_of_nonneg_left hρb (by positivity : 0 ≤ 2*(B+1))
    have hm' := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4*(B+1))
    nlinarith
  · intro y _
    rw [graphHeight_gradient_energy hχ]
    nlinarith [sq_nonneg (deriv χ (y 0))]
  · intro y hy
    exact hBbound y (by
      change dist y 0 ≤ 1
      rw [dist_zero_right]
      have hh := (hclbounds y (subset_closure hy)).1
      linarith)
  · exact hε
  · exact hu.mono hsubcl
  · exact fun y hy => hu2 y (hsub hy)
  · exact fun y hy => hΔ y (hsub hy)
  · exact fun y hy => hvalue y (hsubcl hy)
  · exact fun y hy => hzero y (hclbounds y hy).2

end PlanarArxiv.BoundaryBarrier
