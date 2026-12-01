import PaperMatching

set_option autoImplicit false
noncomputable section
open Set Metric InnerProductSpace Filter
open PDELibNextR7.MovingProjection PDELibNextR25.PlanarGreenRobin
open scoped Topology
namespace PlanarArxiv.GreenBounds

/-- The logarithmic term from the boundary lift is bounded using only the
    distances of boundary points to the pole. No Green comparison is assumed. -/
theorem two_sided (A : Domain) {ξ : ℂ} {r R : ℝ}
    (hr : 0<r) (hR : 0<R) (hsep : Separated A r ξ)
    (hdiam : ∀ z∈frontier A.region, ‖z-ξ‖≤R) {x : ℂ}
    (hx : x∈closure A.region) (hne : x≠ξ) :
    Real.log (r/‖x-ξ‖)/(2*Real.pi) ≤ kernel A ξ x ∧
    kernel A ξ x ≤ Real.log (R/‖x-ξ‖)/(2*Real.pi) := by
  have hh := lift_bounds A (regularData_continuous hr hsep)
    (m:=4*Real.log r) (M:=4*Real.log R) (by
      intro z hz
      rw [regularData_eq_log]
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hr (hsep z hz)) (by norm_num),
        mul_le_mul_of_nonneg_left (Real.log_le_log (hr.trans_le (hsep z hz)) (hdiam z hz)) (by norm_num)⟩) x hx
  change 4*Real.log r ≤ regularLift A ξ x ∧ regularLift A ξ x ≤ 4*Real.log R at hh
  unfold kernel fundamental regularPart
  rw [Real.log_div hr.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)),
    Real.log_div hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  constructor <;> field_simp <;> linarith [hh.1,hh.2]

/-- A punctured-domain maximum principle gives the sign of the actual
    Dirichlet kernel everywhere off its pole, including on the boundary. -/
theorem nonneg (A : Domain) {ξ : ℂ} (hξ : ξ∈A.region)
    {x : ℂ} (hx : x∈closure A.region) (hne : x≠ξ) : 0 ≤ kernel A ξ x := by
  obtain ⟨r,hr,hsep⟩ := PDELibNextR9.HarmonicCenterC1.exists_separated_of_mem hξ
  let R := diam (closure A.region)+1
  have hR : 0<R := by dsimp [R]; positivity
  have hb z (hz : z∈frontier A.region) : ‖z-ξ‖≤R := by
    have h := dist_le_diam_of_mem A.compact.isBounded (frontier_subset_closure hz) (subset_closure hξ)
    rw [dist_eq_norm] at h
    dsimp [R]
    linarith
  have hnear (z : ℂ) (hz : z∈closure A.region) (hn : z≠ξ) (hd : ‖z-ξ‖≤r) :
      0≤kernel A ξ z :=
    (div_nonneg (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).mpr hd))
      (by positivity)).trans (two_sided A hr hR hsep hb hz hn).1
  by_cases hdist : ‖x-ξ‖≤r
  · exact hnear x hx hne hdist
  by_cases hxΩ : x∈A.region
  · let O := A.region ∩ (closedBall ξ r)ᶜ
    have ho : IsOpen O := A.isOpen.inter isClosed_closedBall.isOpen_compl
    have hc : closure O ⊆ closure A.region := closure_mono inter_subset_left
    have hout : closure O ⊆ (ball ξ r)ᶜ :=
      closure_minimal (fun z hz h=>hz.2 (ball_subset_closedBall h)) isOpen_ball.isClosed_compl
    have hoff {z : ℂ} (hz : z∈closure O) : z≠ξ :=
      fun he=>hout hz (he ▸ mem_ball_self hr)
    have hcon : ContinuousOn (kernel A ξ) (closure O) :=
      ((((continuous_id.sub continuous_const).norm.continuousOn.log
        (fun z hz=>norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hoff hz)))).neg.div_const _).sub
          ((regularPart_harmonic hξ).2.mono hc))
    have harm (z : ℂ) (hz : z∈interior O) :=
      (harmonic_kernel hξ ((interior_subset hz : z∈O).1) (hoff (subset_closure (interior_subset hz)))).neg
    have hmax := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
      (f := -(kernel A ξ)) (s:=O) (C:=0)
      (A.compact.of_isClosed_subset isClosed_closure hc) hcon.neg.upperSemicontinuousOn
      (fun z hz=>(harm z hz).1) (fun z hz=>(harm z hz).2.self_of_nhds.ge)
      (by
        intro z hz
        change -(kernel A ξ z)≤0
        apply neg_nonpos.mpr
        have hzc := frontier_subset_closure hz
        by_cases hza : z∈A.region
        · apply hnear z (hc hzc) (hoff hzc)
          by_contra h
          apply hz.2
          rw [ho.interior_eq]
          exact ⟨hza,fun hm=>h (by simpa only [mem_closedBall,dist_eq_norm] using hm)⟩
        · have hzf : z∈frontier A.region := ⟨hc hzc,fun hm=>hza (interior_subset hm)⟩
          exact (kernel_boundary hξ hzf).ge)
    have hxo : x∈O := ⟨hxΩ,fun h=>hdist (by simpa only [mem_closedBall,dist_eq_norm] using h)⟩
    exact neg_nonpos.mp (hmax x (subset_closure hxo))
  · exact (kernel_boundary hξ ⟨hx,fun h=>hxΩ (interior_subset h)⟩).ge

end PlanarArxiv.GreenBounds
