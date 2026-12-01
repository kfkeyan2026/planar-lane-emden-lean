import DiskAllPositiveOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.DiskPrescribedHeight
open DiskRadialFamily

/-- A total real-parameter peak function. Its positive-exponent branch is
the genuine selected solution, and every original positive solution agrees. -/
def secondPeak (p q : ℝ) : ℝ :=
  if h : 1<p ∧ 1<q then (selectedSolution ⟨(p,q),h⟩).v 0 else 0

theorem secondPeak_eq_actual {p q : ℝ} (hp : 1<p) (hq : 1<q)
    (S : Solution unitDisk p q) : secondPeak p q=S.v 0 := by
  rw [secondPeak,dif_pos ⟨hp,hq⟩]
  exact ((DiskAllPositive.actual_solution_eq_selected hp hq S) 0
    (subset_closure (by change dist (0:Plane) 0 < 1; simp))).2.symm

theorem secondPeak_continuousOn {p : ℝ} (hp : 1<p) :
    ContinuousOn (secondPeak p) (Ioi 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz : Continuous (fun q : Ioi (1:ℝ)=>(⟨(p,(q:ℝ)),hp,q.property⟩:Exponents)) :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hc := continuous_selected_profiles.2.comp
    (hz.prodMk (continuous_const (y:=(⟨0,by norm_num,by norm_num⟩:UnitRadius))))
  convert! hc using 1
  funext q
  change secondPeak p (q:ℝ) = selectedProfileV ⟨(p,(q:ℝ)),hp,q.property⟩ 0
  rw [secondPeak,dif_pos ⟨hp,q.property⟩]
  simp only [selectedSolution,selectedPlaneV,norm_zero]

theorem actual_second_peak_intermediate {p Q H : ℝ} (hp : 1<p) (hpQ : p ≤ Q)
    (hleft : secondPeak p p ≤ H) (hright : H ≤ secondPeak p Q) :
    ∃ q∈Icc p Q, ∀S : Solution unitDisk p q,S.v 0=H := by
  have hc := (secondPeak_continuousOn hp).mono (fun x (hx : x∈Icc p Q)=>lt_of_lt_of_le hp hx.1)
  obtain ⟨q,hq,hvalue⟩ := intermediate_value_Icc hpQ hc ⟨hleft,hright⟩
  refine ⟨q,hq,?_⟩
  intro S
  rw [←secondPeak_eq_actual hp (hp.trans_le hq.1) S]
  exact hvalue

end PlanarPDE.DiskPrescribedHeight


