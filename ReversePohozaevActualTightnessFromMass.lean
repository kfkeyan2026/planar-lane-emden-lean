import ReversePohozaevActualFiniteMass
import ReversePohozaevTightnessLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
open RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_no_additional_mass_algebra {a b A B : ℝ}
    (ha : 2<a) (hb : 2<b) (hab : a*b=2*(a+b))
    (hA : a≤A) (hB : b≤B) (hAB : A*B≤2*(A+B)) : A=a ∧ B=b := by
  have hxy := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)
  have hax := mul_nonneg (by linarith : 0≤a-2) (sub_nonneg.mpr hB)
  have hby := mul_nonneg (by linarith : 0≤b-2) (sub_nonneg.mpr hA)
  constructor
  · nlinarith
  · nlinarith

/-- The same actual truncated rescaled sources are ordinarily tight once
their total masses converge to those of the actual local limits. -/
theorem actual_source_tightness_of_total_mass_limits {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {U V : E→ℝ}
    (hU : Continuous U) (hV : Continuous V)
    (hu : ∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hIU : Integrable (fun x=>Real.exp (U x)))
    (hIV : Integrable (fun x=>Real.exp (V x)))
    (hmu : Tendsto (fun n=>∫x,s.sourceU n x) atTop (𝓝 (∫x,Real.exp (V x))))
    (hnu : Tendsto (fun n=>∫x,s.sourceV n x) atTop (𝓝 (∫x,Real.exp (U x)))) :
    s.OrdinaryTightness := by
  have hi n := s.truncated_sources_integrable n
  have hloc := s.actual_closed_ball_integral_limits hU hV hu hv
  have htotal : Tendsto (fun n=>∫x,s.sourceU n x+s.sourceV n x) atTop
      (𝓝 (∫x,Real.exp (V x)+Real.exp (U x))) := by
    simp_rw [integral_add (hi _).1 (hi _).2]
    rw [integral_add hIV hIU]
    exact hmu.add hnu
  have hlocal : ∀K:ℝ,0<K→Tendsto
      (fun n=>∫x in closedBall (0:E) K,s.sourceU n x+s.sourceV n x) atTop
      (𝓝 (∫x in closedBall (0:E) K,Real.exp (V x)+Real.exp (U x))) := by
    intro K _
    simp_rw [integral_add (hi _).1.integrableOn (hi _).2.integrableOn]
    rw [integral_add hIV.integrableOn hIU.integrableOn]
    exact (hloc K).1.add (hloc K).2
  have ht := ordinary_tightness_of_local_total_convergence
    (fun n x=>s.sourceU n x+s.sourceV n x)
    (fun x=>Real.exp (V x)+Real.exp (U x))
    (fun n=>(hi n).1.add (hi n).2) (hIV.add hIU) hlocal htotal
  intro ε hε
  obtain ⟨K,hK,he⟩ := ht ε hε
  refine ⟨K,hK,he.mono ?_⟩
  intro n hn
  have htail := s.source_tail_integrals n K
  rw [integral_add (hi n).1.integrableOn (hi n).2.integrableOn,htail.1,htail.2] at hn
  have hsub : {x:E|K<‖x‖ ∧ ‖x‖<s.radius n}⊆ball (0:E) (s.radius n) := by
    intro x hx
    simpa only [mem_ball,dist_zero_right] using hx.2
  have hii := s.local_integrals_finite n
  rw [integral_add (hii.1.mono_set hsub) (hii.2.2.1.mono_set hsub)]
  exact hn.le

end RadialPower.ReversePohozaev
