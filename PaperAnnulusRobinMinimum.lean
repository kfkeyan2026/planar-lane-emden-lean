import PaperAnnulusRobinCurvature

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

theorem logRadius_mem {r b s:ℝ} (hr:0<r) (hs:r < s) (hsb:s < b):
    Real.log (s/b)∈Ioo (Real.log (r/b)) 0:=by
  have hb:0<b:=(hr.trans hs).trans hsb
  exact ⟨Real.log_lt_log (div_pos hr hb) (div_lt_div_of_pos_right hs hb),
    Real.log_neg (div_pos (hr.trans hs) hb) ((div_lt_one hb).mpr hsb)⟩

theorem robin_eq_logRadius {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {x:E} (hx:x∈annulus r b):
    Perron.robinValue (annulusDomain r b hr hrb) hg x=
      logRobin hr hrb hg (Real.log (‖x‖/b)) := by
  have hb:=hr.trans hrb
  have h₀:=hr.trans hx.1
  rw [annulus_robin_formula hr hrb hg hx,annularRegular_diagonal hb
    (by simpa only [complexPlaneIsometry.symm.norm_map] using h₀),complexPlaneIsometry.symm.norm_map,
    logRobin_formula hr hrb hg (logRadius_mem hr hx.1 hx.2)]

theorem logRobin_deriv_strictMono {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) :
    StrictMonoOn (deriv (logRobin hr hrb hg)) (Ioo (Real.log (r/b)) 0) := by
  have hb:=hr.trans hrb
  have hL:=Real.log_neg (div_pos hr hb) ((div_lt_one hb).mpr hrb)
  have hη:0 < -1/(Real.pi*Real.log (r/b)):=div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg Real.pi_pos hL)
  have hC:ContDiffOn ℝ 2 (logRobin hr hrb hg) (Ioo (Real.log (r/b)) 0):=
    fun _ hx=>(logRobin_C2 hr hrb hg hx).contDiffWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) ((hC.deriv_of_isOpen isOpen_Ioo (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousOn)
  intro x hx
  exact hη.trans_le (logRobin_second_derivative hr hrb hg (interior_subset hx))

/-- The only critical log radius is the global minimizing radius; its
second derivative is strictly positive. All angles at that radius attain
the minimum of the actual Robin function. -/
theorem annulus_unique_log_radius {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) :
    let D:=annulusDomain r b hr hrb
    let f:=logRobin hr hrb hg
    ∃u∈Ioo (Real.log (r/b)) 0,deriv f u=0 ∧ 0<deriv (deriv f) u ∧
      (∀v∈Ioo (Real.log (r/b)) 0,deriv f v=0↔v=u) ∧
      ∀x∈D.region,IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg x) ↔
        Real.log (‖x‖/b)=u := by
  intro D f
  have hb:=hr.trans hrb
  obtain ⟨a,ha,hmin⟩:=Concentration.robin_minimum_attained D hg (annulus_preconnected hr)
  let u:=Real.log (‖a‖/b)
  have hu:=logRadius_mem hr ha.1 ha.2
  have hvanish (x:E) (hx:x∈D.region) (h:IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg x)):
      deriv f (Real.log (‖x‖/b))=0:=by
    have hl:IsLocalMin f (Real.log (‖x‖/b)):=by
      filter_upwards [isOpen_Ioo.mem_nhds (logRadius_mem hr hx.1 hx.2)] with v hv
      change logRobin hr hrb hg (Real.log (‖x‖/b))≤logRobin hr hrb hg v
      rw [←robin_eq_logRadius hr hrb hg hx]
      exact h.2 (mem_image_of_mem _ (positiveRay_mem hr hrb hv))
    exact hl.deriv_eq_zero
  have hz:deriv f u=0:=hvanish a ha hmin
  have hcrit (v:ℝ) (hv:v∈Ioo (Real.log (r/b)) 0):deriv f v=0 ↔ v=u:=by
    refine ⟨fun h=>(logRobin_deriv_strictMono hr hrb hg).injOn hv hu (h.trans hz.symm),?_⟩
    rintro rfl;exact hz
  have hL:=Real.log_neg (div_pos hr hb) ((div_lt_one hb).mpr hrb)
  have hη:0 < -1/(Real.pi*Real.log (r/b)):=div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg Real.pi_pos hL)
  refine ⟨u,hu,hz,hη.trans_le (logRobin_second_derivative hr hrb hg hu),hcrit,?_⟩
  intro x hx
  refine ⟨fun h=>(hcrit _ (logRadius_mem hr hx.1 hx.2)).mp (hvanish x hx h),?_⟩
  intro he
  have heq:Perron.robinValue D hg x=Perron.robinValue D hg a:=by
    rw [robin_eq_logRadius hr hrb hg hx,robin_eq_logRadius hr hrb hg ha,he]
  rwa [heq]

end PlanarArxiv.AnnularGreen
