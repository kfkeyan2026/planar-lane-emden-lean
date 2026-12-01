import ReversePohozaevActualTightnessFromMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
open RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original no-additional-mass lemma for the actual same rescaled
sources. Inner-to-outer mass domination is derived from local convergence. -/
theorem original_no_additional_mass {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {U V : E→ℝ} {a b A B : ℝ}
    (hU : Continuous U) (hV : Continuous V)
    (hu : ∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hma : (∫x,Real.exp (V x))/(2*Real.pi)=a)
    (hmb : (∫x,Real.exp (U x))/(2*Real.pi)=b)
    (ha : 2<a) (hb : 2<b) (hab : a*b=2*(a+b))
    (hmu : Tendsto (fun n=>∫x,s.sourceU n x) atTop (𝓝 (2*Real.pi*A)))
    (hnu : Tendsto (fun n=>∫x,s.sourceV n x) atTop (𝓝 (2*Real.pi*B)))
    (hAB : A*B≤2*(A+B)) : A=a ∧ B=b ∧ s.OrdinaryTightness := by
  obtain ⟨hIV,hIU,hba,hbb⟩ := actual_entire_masses_finite s hU hV hu hv hmu hnu
  rw [hma] at hba
  rw [hmb] at hbb
  obtain ⟨hAa,hBb⟩ := actual_no_additional_mass_algebra ha hb hab hba hbb hAB
  refine ⟨hAa,hBb,?_⟩
  have hma' : (∫x,Real.exp (V x))=2*Real.pi*A := by
    rw [hAa]
    have hh := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hma
    simpa only [mul_comm a] using hh
  have hmb' : (∫x,Real.exp (U x))=2*Real.pi*B := by
    rw [hBb]
    have hh := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hmb
    simpa only [mul_comm b] using hh
  exact actual_source_tightness_of_total_mass_limits s hU hV hu hv hIU hIV
    (by rwa [hma']) (by rwa [hmb'])

end RadialPower.ReversePohozaev
