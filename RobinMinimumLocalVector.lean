import RobinMinimumLocalHorizontal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum

theorem exists_local_vertical_transport {e d : ℝ} (he : 0 < e) (hd : |d| ≤ e) :
    ∃T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),SmoothAreaProperties T ∧
      (∀z,|z.1| < e/4 → |z.2| < e → T z = z+(0,d)) ∧
      (∀z,2*e ≤ |z.1| ∨ 4*e ≤ |z.2| → T z = z) := by
  obtain ⟨T,hT,hnear,hfar⟩ := exists_local_horizontal_transport he hd
  let s := Homeomorph.prodComm ℝ ℝ
  refine ⟨(s.trans T).trans s,(smoothArea_swap.trans hT).trans smoothArea_swap,?_,?_⟩
  · intro z hx hy
    change Prod.swap (T (Prod.swap z)) = z+(0,d)
    rw [hnear (Prod.swap z) hy hx]
    ext <;> simp
  · intro z hz
    change Prod.swap (T (Prod.swap z)) = z
    rw [hfar (Prod.swap z) hz.symm]
    rfl

/-- Every sufficiently small vector is realized by a genuine smooth
area-preserving local translation with uniformly bounded support. -/
theorem exists_local_vector_transport {e : ℝ} (he : 0 < e) {d : ℝ × ℝ}
    (hd : ‖d‖ < e/8) :
    ∃T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),SmoothAreaProperties T ∧
      (∀z,‖z‖ < e/8 → T z = z+d) ∧
      (∀z,4*e ≤ ‖z‖ → T z = z) ∧
      tsupport (fun z => T z-z) ⊆ closedBall 0 (4*e) ∧
      HasCompactSupport (fun z => T z-z) := by
  have hd1 : |d.1| < e/8 := (norm_fst_le d).trans_lt hd
  have hd2 : |d.2| < e/8 := (norm_snd_le d).trans_lt hd
  obtain ⟨H,hH,hHnear,hHfar⟩ := exists_local_horizontal_transport he (d := d.1) (by linarith)
  obtain ⟨V,hV,hVnear,hVfar⟩ := exists_local_vertical_transport he (d := d.2) (by linarith)
  let T := H.trans V
  have hfar : ∀z,4*e ≤ ‖z‖ → T z = z := by
    intro z hz
    have hz' : 4*e ≤ |z.1| ∨ 4*e ≤ |z.2| := by
      simpa only [Prod.norm_def,Real.norm_eq_abs,le_max_iff] using hz
    have hh : H z = z := hHfar z (hz'.imp id (by intro h; linarith))
    have hv : V z = z := hVfar z (hz'.imp (by intro h; linarith) id)
    change V (H z) = z
    rw [hh,hv]
  have hs : tsupport (fun z => T z-z) ⊆ closedBall 0 (4*e) := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    simp only [mem_closedBall,dist_zero_right]
    by_contra hn
    exact hz (sub_eq_zero.mpr (hfar z (le_of_not_ge hn)))
  refine ⟨T,hH.trans hV,?_,hfar,hs,?_⟩
  · intro z hz
    have hx : |z.1| < e/8 := (norm_fst_le z).trans_lt hz
    have hy : |z.2| < e/8 := (norm_snd_le z).trans_lt hz
    have hh : H z = z+(d.1,0) := hHnear z (by linarith) (by linarith)
    change V (H z) = z+d
    rw [hh,hVnear]
    · ext <;> simp [add_assoc]
    · change |z.1+d.1| < e/4
      exact (abs_add_le _ _).trans_lt (by linarith)
    · change |z.2+0| < e
      simpa only [add_zero] using (show |z.2| < e by linarith)
  · exact (isCompact_closedBall (0 : ℝ × ℝ) (4*e)).of_isClosed_subset
      (isClosed_tsupport _) hs

end PlanarPDE.RobinMinimum
