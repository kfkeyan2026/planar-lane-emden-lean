import ReversePohozaevActualOuter
import ReversePohozaevActualTightnessFromMass
import ReversePohozaevFiniteMassIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open RadialPower.LocalDefects RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original sufficient outer criterion. The actual inner PDE,
finite masses, nonradial mass identity, equality of inner and outer
masses, and ordinary tightness are all derived for the same sequence. -/
theorem original_pohozaev_tightness_conditions {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {a b : ℝ} {U V : E→ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hu : ∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hu2 : ∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (helim : Tendsto e atTop (𝓝 0))
    (hupper : ∀ᶠ n in atTop, ∀ x ∈ ball (s.ξ n) s.ρ,
      (s.solution n).u x / s.A n ≤ 1 + e n ∧
        (s.solution n).v x / s.B n ≤ 1 + e n)
    (hmu : ∀ r ∈ Ioc 0 s.ρ, Tendsto
      (fun n => (s.q n / s.A n) *
        (∫ x in ball (s.ξ n) r, ((s.solution n).v x) ^ (s.p n)))
      atTop (𝓝 (2 * Real.pi * a)))
    (hnu : ∀ r ∈ Ioc 0 s.ρ, Tendsto
      (fun n => (s.p n / s.B n) *
        (∫ x in ball (s.ξ n) r, ((s.solution n).u x) ^ (s.q n)))
      atTop (𝓝 (2 * Real.pi * b)))
    (H J : E → ℝ)
    (hregular : ∃ η : ℝ, 0 < η ∧
      ContDiffOn ℝ 1 H (ball 0 η) ∧ ContDiffOn ℝ 1 J (ball 0 η))
    (hgU : ∀ r ∈ Ioo 0 s.ρ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x : E, r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
        ‖DeGiorgi.smoothGradField
            (fun y => s.q n / s.A n * (s.solution n).u y) (s.ξ n + x) -
          DeGiorgi.smoothGradField
            (logPolePotential 0 (2 * Real.pi * a) H) x‖ < ε)
    (hgV : ∀ r ∈ Ioo 0 s.ρ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x : E, r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
        ‖DeGiorgi.smoothGradField
            (fun y => s.p n / s.B n * (s.solution n).v y) (s.ξ n + x) -
          DeGiorgi.smoothGradField
            (logPolePotential 0 (2 * Real.pi * b) J) x‖ < ε) :
    a*b≤2*(a+b) ∧
      Integrable (fun x=>Real.exp (V x)) ∧ Integrable (fun x=>Real.exp (U x)) ∧
      2<a ∧ 2<b ∧ a*b=2*(a+b) ∧
      (∫x,Real.exp (V x))=2*Real.pi*a ∧
      (∫x,Real.exp (U x))=2*Real.pi*b ∧ s.OrdinaryTightness := by
  have hout := actual_sequence_outer_mass_inequality s e he helim hupper hmu hnu H J hregular hgU hgV
  have hm := hmu s.ρ ⟨s.ρ_pos,le_rfl⟩
  have hn := hnu s.ρ ⟨s.ρ_pos,le_rfl⟩
  obtain ⟨hIV,hIU,_hapos,_hbpos,hba,hbb,hP⟩ :=
    physical_mass_limits_give_finite_entire_solution s hU hV hu hv hu2 hv2 hm hn
  have hpu := fun x=>(hP x).1
  have hpv := fun x=>(hP x).2
  have hinner := actual_finite_mass_entire_pair_mass_identity hU hV hpu hpv hIU hIV
  obtain ⟨ha,hb⟩ := actual_entire_exponential_masses_gt_two hU hV hpu hpv hIU hIV
  obtain ⟨hea,heb⟩ := actual_no_additional_mass_algebra ha hb hinner hba hbb hout
  have hma : (∫x,Real.exp (V x))=2*Real.pi*a := by
    have hh := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hea.symm
    simpa only [mul_comm a] using hh
  have hmb : (∫x,Real.exp (U x))=2*Real.pi*b := by
    have hh := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp heb.symm
    simpa only [mul_comm b] using hh
  have htU : Tendsto (fun n=>∫x,s.sourceU n x) atTop (𝓝 (∫x,Real.exp (V x))) := by
    rw [hma]
    exact hm.congr (fun n=>(actual_sources_physical_integrals s n).1.symm)
  have htV : Tendsto (fun n=>∫x,s.sourceV n x) atTop (𝓝 (∫x,Real.exp (U x))) := by
    rw [hmb]
    exact hn.congr (fun n=>(actual_sources_physical_integrals s n).2.symm)
  refine ⟨hout,hIV,hIU,?_,?_,?_,hma,hmb,?_⟩
  · simpa only [hea] using ha
  · simpa only [heb] using hb
  · simpa only [hea,heb] using hinner
  · exact actual_source_tightness_of_total_mass_limits s hU.continuous hV.continuous
      hu hv hIU hIV htU htV

end RadialPower.ReversePohozaev
