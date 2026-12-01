import PaperLocalLogHopf

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- Quantitative Hopf estimate from a real interior tangent ball and the
within derivative of the original function. No ambient boundary C2
extension or assumed normal derivative is used. -/
theorem interior_tangent_ball_normal_lower {Ω : Set E} {w : E→ℝ}
    (hc : ContinuousOn w (closure Ω))
    (hw : ∀x∈Ω,ContDiffAt ℝ 2 w x)
    (hn : ∀x∈closure Ω,0 ≤ w x)
    (hlap : ∀x∈Ω,Laplacian.laplacian w x ≤ 0)
    {x₀ n : E} {r m : ℝ} (hr : 0<r) (hnorm : ‖n‖=1)
    (hball : ball (x₀-r•n) r⊆Ω)
    (hinner : ∀x∈closedBall (x₀-r•n) (r/2),m ≤ w x)
    (hw0 : w x₀=0) (hd : DifferentiableWithinAt ℝ w (closure Ω) x₀) :
    m/(r*Real.log 2) ≤ -fderivWithin ℝ w (closure Ω) x₀ n := by
  let a := x₀-r•n
  have hnorm_path (t : ℝ) (ht : t<r) : ‖x₀-t•n-a‖=r-t := by
    have he : x₀-t•n-a=(r-t)•n := by dsimp only [a]; module
    rw [he,norm_smul,hnorm,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht)]
  have hbar := local_log_annulus_comparison hc hw hn hlap hr hball hinner
  have hp : HasDerivAt (fun t:ℝ=>x₀-t•n) (-n) 0 := by
    convert! (hasDerivAt_const (0:ℝ) x₀).fun_sub ((hasDerivAt_id (0:ℝ)).smul_const n) using 1
    simp only [one_smul,zero_sub]
  have hmap : MapsTo (fun t:ℝ=>x₀-t•n) (Ioo 0 (r/2)) (closure Ω) := by
    intro t ht
    apply subset_closure
    apply hball
    change ‖x₀-t•n-a‖<r
    rw [hnorm_path t (by linarith [ht.2])]
    linarith [ht.1]
  have hdw : HasDerivWithinAt (fun t:ℝ=>w (x₀-t•n))
      (-fderivWithin ℝ w (closure Ω) x₀ n) (Ioo 0 (r/2)) 0 := by
    simpa only [Function.comp_def,map_neg] using
      hd.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hp.hasDerivWithinAt hmap
        (by simp only [zero_smul,sub_zero])
  have hnh : 𝓝[Ioo (0:ℝ) (r/2)] 0=𝓝[>] 0 := by
    change 𝓝[Ioi (0:ℝ)∩Iio (r/2)] 0=𝓝[>] 0
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr)))
  have hwlim : Tendsto (fun t:ℝ=>t⁻¹*w (x₀-t•n)) (𝓝[>] 0)
      (𝓝 (-fderivWithin ℝ w (closure Ω) x₀ n)) := by
    have hh := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioo 0 (r/2) by simp)).mp hdw
    have hslope : slope (fun t:ℝ=>w (x₀-t•n)) 0 = fun t:ℝ=>t⁻¹*w (x₀-t•n) := by
      funext t
      simp only [slope_def_field,sub_zero,zero_smul,hw0,div_eq_mul_inv,mul_comm]
    rwa [hslope,hnh] at hh
  have hdg : HasDerivAt (fun t:ℝ=>(m/Real.log 2)*(Real.log r-Real.log (r-t)))
      (m/(r*Real.log 2)) 0 := by
    have hh := ((((hasDerivAt_const (0:ℝ) r).sub (hasDerivAt_id 0)).log
      (by simpa using hr.ne')).const_sub (Real.log r)).const_mul (m/Real.log 2)
    convert! hh using 1
    dsimp
    ring
  have hglim : Tendsto (fun t:ℝ=>t⁻¹*((m/Real.log 2)*(Real.log r-Real.log (r-t))))
      (𝓝[>] 0) (𝓝 (m/(r*Real.log 2))) := by
    simpa only [zero_add,sub_zero,sub_self,mul_zero,smul_eq_mul] using hdg.tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto hglim hwlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr))] with t ht ht2
  have ht0 : 0<t := ht
  have htR : t<r := by linarith
  have hh := hbar (x₀-t•n)
    (by rw [hnorm_path t htR]; linarith)
    (by rw [hnorm_path t htR]; linarith)
  rw [hnorm_path t htR] at hh
  exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht0.le)

end PlanarArxiv.BoundaryFlux
