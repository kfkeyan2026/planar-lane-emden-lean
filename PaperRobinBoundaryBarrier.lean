import PaperRobinLowerBound
import PaperConstructionGreenData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Filter Set Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.Perron
open PDELibNextR25.PlanarGreenRobin
open PDELibNextR7.MovingProjection

/-- Move inside a tangent exterior disk by distance t. Every point of the
closed domain stays at least t away from this new exterior pole. -/
theorem exterior_pole_at_depth {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S:Set E} {a b:E} {t:ℝ} (ht:0<t) (htr:t≤dist a b) (hs:∀x∈S,dist a b≤dist x b) :
    ∃w:E,dist a w=t ∧ ∀x∈S,t≤dist x w := by
  let r:=dist a b
  have hr:0<r:=ht.trans_le htr
  let w:=b+(1-t/r) • (a-b)
  have hfac:0≤1-t/r:=sub_nonneg.mpr ((div_le_one hr).mpr htr)
  have hwb:dist w b=r-t:=by
    rw [dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hfac,←dist_eq_norm]
    change (1-t/r)*r=r-t
    field_simp
  have haw:dist a w=t:=by
    have he:a-w=(t/r) • (a-b):=by
      dsimp only [w]
      rw [sub_smul,one_smul]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht.le hr.le),←dist_eq_norm]
    exact div_mul_cancel₀ _ hr.ne'
  refine ⟨w,haw,fun x hx=>?_⟩
  have hd:=dist_triangle x w b
  rw [hwb] at hd
  linarith [hs x hx]

private theorem exterior_log_harmonic (A:Domain) {w:ℂ} (hw:w∉closure A.region) :
    HarmonicContOnCl (fundamental w) A.region := by
  apply HarmonicOnNhd.harmonicContOnCl
  intro x hx
  have hne:x-w≠0:=sub_ne_zero.mpr (fun h=>hw (h ▸ hx))
  have hlog:=(show AnalyticAt ℂ (fun z:ℂ=>z-w) x by fun_prop).harmonicAt_log_norm hne
  convert hlog.const_smul (c:= -(2*Real.pi)⁻¹) using 1
  funext z
  simp only [fundamental,Pi.smul_apply,smul_eq_mul]
  ring

/-- Comparison of the true regular part with the field of an exterior
pole. Only the separation and the boundary data enter the comparison. -/
theorem robin_near_exterior_pole (A:Domain) {z w:ℂ} {t:ℝ}
    (hz:z∈A.region) (ht:0<t) (hw:∀x∈closure A.region,t≤dist x w) (hzw:dist z w≤2*t) :
    -Real.log (6*t)/(2*Real.pi) ≤ robin A z := by
  have hwout:w∉closure A.region:=by
    intro hh
    have := hw w hh
    simp only [dist_self,not_le_of_gt ht] at this
  have hpos:0<2*Real.pi:=by positivity
  let B:=fun x=>fundamental w x-Real.log 3/(2*Real.pi)-regularPart A z x
  have hB:HarmonicContOnCl B A.region:=
    ((exterior_log_harmonic A hwout).sub harmonicContOnCl_const).sub (regularPart_harmonic hz)
  have hbd (x:ℂ) (hx:x∈frontier A.region):B x≤0:=by
    have hz':x≠z:=by
      rintro rfl
      exact hx.2 (by rwa [A.isOpen.interior_eq])
    have hd:dist x z≤3*dist x w:=by
      have h:=dist_triangle x w z
      rw [dist_comm w z] at h
      linarith [hw x (frontier_subset_closure hx)]
    have hlog:=Real.log_le_log (dist_pos.mpr hz') hd
    rw [Real.log_mul (by norm_num) (ht.trans_le (hw x (frontier_subset_closure hx))).ne'] at hlog
    dsimp only [B]
    rw [regularPart_boundary hz hx]
    simp only [fundamental,←dist_eq_norm]
    field_simp
    linarith
  have hcmp:=PDELib.Elliptic.MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier A.compact
    hB.2.upperSemicontinuousOn (fun x hx=>(hB.1 x (A.isOpen.interior_eq ▸ hx)).1)
    (fun x hx=>(hB.1 x (A.isOpen.interior_eq ▸ hx)).2.self_of_nhds.ge) hbd z (subset_closure hz)
  have hlog:=Real.log_le_log (ht.trans_le (hw z (subset_closure hz))) hzw
  have he:6*t=3*(2*t):=by ring
  rw [he,Real.log_mul (by norm_num) (by positivity)]
  change -Real.log ‖z-w‖/(2*Real.pi)-Real.log 3/(2*Real.pi)-robin A z≤0 at hcmp
  rw [←dist_eq_norm] at hcmp
  have hle:=div_le_div_of_nonneg_right hlog hpos.le
  rw [neg_div,add_div]
  rw [neg_div] at hcmp
  linarith only [hcmp,hle]

end PlanarArxiv.Perron
