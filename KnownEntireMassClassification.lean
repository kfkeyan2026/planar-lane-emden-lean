import KnownEntireNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory RadialShooting InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire

/-- For two actual finite-mass entire pairs, radialization at their own
centers preserves the physical masses and supplies common affine uniqueness. -/
theorem actual_centered_prescribed_mass_unique {u₁ v₁ u₂ v₂:Plane → ℝ}
    (hu₁:ContDiff ℝ 2 u₁) (hv₁:ContDiff ℝ 2 v₁)
    (hPu₁:∀x,-Laplacian.laplacian u₁ x=Real.exp (v₁ x))
    (hPv₁:∀x,-Laplacian.laplacian v₁ x=Real.exp (u₁ x))
    (hiu₁:Integrable (fun x => Real.exp (u₁ x)))
    (hiv₁:Integrable (fun x => Real.exp (v₁ x)))
    (hu₂:ContDiff ℝ 2 u₂) (hv₂:ContDiff ℝ 2 v₂)
    (hPu₂:∀x,-Laplacian.laplacian u₂ x=Real.exp (v₂ x))
    (hPv₂:∀x,-Laplacian.laplacian v₂ x=Real.exp (u₂ x))
    (hiu₂:Integrable (fun x => Real.exp (u₂ x)))
    (hiv₂:Integrable (fun x => Real.exp (v₂ x)))
    (c₁ c₂:Plane)
    (hrad₁:∀x y,‖x-c₁‖=‖y-c₁‖ → u₁ x=u₁ y ∧ v₁ x=v₁ y)
    (hrad₂:∀x y,‖x-c₂‖=‖y-c₂‖ → u₂ x=u₂ y ∧ v₂ x=v₂ y)
    (hA:(∫x,Real.exp (v₁ x))=(∫x,Real.exp (v₂ x)))
    (hB:(∫x,Real.exp (u₁ x))=(∫x,Real.exp (u₂ x))) :
    ∃t:ℝ,0<t ∧ ∃y₀:Plane,∀x:Plane,
      u₂ x=u₁ (t • (x-y₀))+2*Real.log t ∧
      v₂ x=v₁ (t • (x-y₀))+2*Real.log t := by
  let A₁:=centeredEntire hu₁ hv₁ hPu₁ hPv₁ c₁ hrad₁
  let A₂:=centeredEntire hu₂ hv₂ hPu₂ hPv₂ c₂ hrad₂
  have h₁:=centeredEntire_mass hu₁ hv₁ hPu₁ hPv₁ c₁ hrad₁ hiu₁ hiv₁
  have h₂:=centeredEntire_mass hu₂ hv₂ hPu₂ hPv₂ c₂ hrad₂ hiu₂ hiv₂
  have hAm:A₁.massA=A₂.massA := by rw [h₁.2.1,h₂.2.1,hA]
  have hBm:A₁.massB=A₂.massB := by rw [h₁.2.2,h₂.2.2,hB]
  obtain ⟨t,ht,he⟩ := A₁.prescribed_mass_unique_dilation A₂ h₁.1 h₂.1 hAm hBm
  refine ⟨t,ht,c₂-t⁻¹ • c₁,fun x => ?_⟩
  have hh:=he (x-c₂)
  change u₂ (c₂+(x-c₂))=u₁ (c₁+t • (x-c₂))+2*Real.log t ∧
    v₂ (c₂+(x-c₂))=v₁ (c₁+t • (x-c₂))+2*Real.log t at hh
  rw [add_sub_cancel] at hh
  have hpoint:t • (x-(c₂-t⁻¹ • c₁))=c₁+t • (x-c₂) := by
    simp only [smul_sub,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    abel
  rwa [hpoint]

/-- Every admissible pair of physical masses is realized by an actual
classical finite-mass entire pair. This is a genuine shooting construction. -/
theorem actual_prescribed_mass_realization {a b:ℝ}
    (ha:2<a) (hb:2<b) (hab:a*b=2*(a+b)) :
    ∃S:PlanarEntireSolution,S.HasFiniteMass ∧ S.massA=a ∧ S.massB=b := by
  have ha0:0<a := by linarith
  have hb0:0<b := by linarith
  obtain ⟨S,hS,_,hA,hB,_⟩ := manuscript_planar_mass_coordinate.1 (a/b) (div_pos ha0 hb0)
  refine ⟨S,hS,hA.trans ?_,hB.trans ?_⟩
  · field_simp
    nlinarith [hab]
  · field_simp
    nlinarith [hab]

end PlanarPDE.KnownEntire
