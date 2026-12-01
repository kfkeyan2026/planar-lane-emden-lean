import PlaneAnnulusComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section

namespace PlaneLiouville

/-- Planar Liouville theorem proved by a genuine logarithmic annulus barrier.
No global maximum or uniform positive potential is assumed. -/
theorem bounded_subharmonic_le {f : Plane → ℝ}
    (hf : ContDiff ℝ 2 f) (hD : ∀ y, 0 ≤ Laplacian.laplacian f y)
    {M : ℝ} (hbound : ∀ y, f y ≤ M) (a x : Plane) : f x ≤ f a := by
  by_contra hbad
  have hlt : f a < f x := lt_of_not_ge hbad
  let c := (f a+f x)/2
  have hca : f a < c := by dsimp [c]; linarith
  have hcx : c < f x := by dsimp [c]; linarith
  have hnb : {y | f y < c} ∈ 𝓝 a := hf.continuous.continuousAt (Iio_mem_nhds hca)
  obtain ⟨d,hd,hdb⟩ := Metric.mem_nhds_iff.mp hnb
  let delta := d/2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hinner : ∀ y, ‖y-a‖ ≤ delta → f y < c := by
    intro y hy
    apply hdb
    change dist y a < d
    rw [dist_eq_norm]
    dsimp [delta] at hy
    linarith
  have hxlo : delta < ‖x-a‖ := by
    by_contra hn
    have hh := hinner x (le_of_not_gt hn)
    linarith
  let L := Real.log ‖x-a‖-Real.log delta
  let eps := (f x-c)/(2*(|L|+1))
  have heps : 0 < eps := by dsimp [eps]; positivity
  have heq : eps*(|L|+1)=(f x-c)/2 := by
    dsimp [eps]
    field_simp
  have hsmall : eps*L < f x-c := by
    have hl := mul_le_mul_of_nonneg_left (le_abs_self L) heps.le
    nlinarith
  let K := (M-c)/eps+Real.log delta
  let R := max (‖x-a‖+1) (Real.exp K)
  have hxhi : ‖x-a‖ < R := (by linarith : ‖x-a‖ < ‖x-a‖+1).trans_le (le_max_left _ _)
  have hlog : K ≤ Real.log R := by
    have hh := Real.log_le_log (Real.exp_pos K) (show Real.exp K ≤ R from le_max_right _ _)
    simpa only [Real.log_exp] using hh
  have houter : ∀ y, ‖y-a‖=R → f y ≤ c+eps*(Real.log R-Real.log delta) := by
    intro y _
    apply (hbound y).trans
    have hm := mul_le_mul_of_nonneg_left hlog heps.le
    have hcanc : eps*((M-c)/eps)=M-c := mul_div_cancel₀ _ (ne_of_gt heps)
    dsimp [K] at hm
    nlinarith
  have hh := annulus_log_comparison hf hD hdelta (fun y hy => (hinner y hy.le).le)
    houter hxlo hxhi
  change f x ≤ c+eps*L at hh
  linarith

theorem bounded_subharmonic_constant {f : Plane → ℝ}
    (hf : ContDiff ℝ 2 f) (hD : ∀ y, 0 ≤ Laplacian.laplacian f y)
    {M : ℝ} (hbound : ∀ y, f y ≤ M) : ∀ x y, f x=f y := by
  intro x y
  exact le_antisymm (bounded_subharmonic_le hf hD hbound y x)
    (bounded_subharmonic_le hf hD hbound x y)

end PlaneLiouville

#print axioms PlaneLiouville.bounded_subharmonic_le
#print axioms PlaneLiouville.bounded_subharmonic_constant

