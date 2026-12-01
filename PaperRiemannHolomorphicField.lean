import PaperRiemannC1Boundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PlanarArxiv.Conformal
namespace RegularRiemannMap
variable {Ω : Set ℂ} (R : RegularRiemannMap Ω)

def boundaryField (s : ℝ) (x : ℂ) : ℂ := R.inverse x * R.derivative (s • R.inverse x)

theorem inverse_mem_closed_disk {x : ℂ} (hx : x ∈ closure Ω) :
    R.inverse x ∈ closedBall 0 1 := by
  rw [←R.inverse_image]
  exact mem_image_of_mem _ hx

theorem contracted_inverse_mem_disk {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {x : ℂ} (hx : x ∈ closure Ω) : s • R.inverse x ∈ ball 0 1 := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (R.inverse_mem_closed_disk hx)) hs0).trans_lt
    (by simpa only [mul_one] using hs1)

theorem derivative_analyticAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ R.derivative z := by
  apply (R.toClosedRiemannMap.forward_analyticAt hz).deriv.congr
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (R.derivative_eq w hw).symm

theorem boundaryField_closed_C1 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ContDiffOn ℝ 1 (R.boundaryField s) (closure Ω) := by
  have hd : ContDiffOn ℝ 1 R.derivative (ball 0 1) := fun z hz =>
    ((R.derivative_analyticAt hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hm : ContDiffOn ℝ 1 (fun x => s • R.inverse x) (closure Ω) := by
    exact R.inverse_C1.const_smul s
  exact R.inverse_C1.mul
    (hd.comp hm (fun x hx => R.contracted_inverse_mem_disk hs0 hs1 hx))

theorem boundaryField_holomorphic {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    DifferentiableOn ℂ (R.boundaryField s) Ω := by
  intro x hx
  have hf := R.toClosedRiemannMap.inverse_analyticAt hx
  have hd := R.derivative_analyticAt (R.contracted_inverse_mem_disk hs0 hs1 (subset_closure hx))
  have hm : AnalyticAt ℂ (fun y => s • R.inverse y) x := by
    have hh := hf.const_smul (c := (s : ℂ))
    change AnalyticAt ℂ (fun y => (s : ℂ) * R.inverse y) x at hh
    simpa only [Complex.real_smul] using hh
  have hh := AnalyticAt.comp (f := fun y => s • R.inverse y) hd hm
  exact (hf.mul hh).differentiableAt.differentiableWithinAt

/-- A single strict contraction of the disk makes the actual holomorphic
field uniformly close to the nondegenerate boundary field on the whole
closed domain. The contraction is chosen independently of any PDE solution. -/
theorem exists_boundaryField_uniform_approximation {ε : ℝ} (hε : 0<ε) :
    ∃ s : ℝ, 0<s ∧ s<1 ∧
      ∀ x ∈ closure Ω, ‖R.boundaryField s x-R.boundaryField 1 x‖<ε := by
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous R.derivative_continuous
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let t : ℝ := min (δ/2) (1/2)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have hthalf : t≤1/2 := min_le_right _ _
  have htδ : t<δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let s : ℝ := 1-t
  have hs0 : 0<s := by dsimp [s]; linarith
  have hs1 : s<1 := by dsimp [s]; linarith
  refine ⟨s,hs0,hs1,?_⟩
  intro x hx
  have hf := R.inverse_mem_closed_disk hx
  have hsf := R.contracted_inverse_mem_disk hs0.le hs1 hx
  have hdist : dist (s • R.inverse x) (R.inverse x)<δ := by
    rw [dist_eq_norm,show s • R.inverse x-R.inverse x=(s-1) • R.inverse x by
      simpa only [one_smul] using (sub_smul s 1 (R.inverse x)).symm,
      norm_smul,Real.norm_eq_abs]
    have habs : |s-1|=t := by dsimp [s]; rw [sub_sub_cancel_left,abs_neg,abs_of_pos ht]
    rw [habs]
    exact ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hf) ht.le).trans_eq (mul_one t)).trans_lt htδ
  have hdiff := hmod (s • R.inverse x) (ball_subset_closedBall hsf) (R.inverse x) hf hdist
  change ‖R.inverse x*R.derivative (s • R.inverse x)-R.inverse x*R.derivative (1 • R.inverse x)‖<ε
  rw [one_smul,←mul_sub,norm_mul]
  calc
    _ ≤ 1*‖R.derivative (s • R.inverse x)-R.derivative (R.inverse x)‖ :=
      mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hf) (norm_nonneg _)
    _ < ε := by simpa only [one_mul,dist_eq_norm] using hdiff

end RegularRiemannMap
end PlanarArxiv.Conformal
