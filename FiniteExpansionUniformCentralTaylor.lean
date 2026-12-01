import FiniteExpansionUniformEvenTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def lastParameterPartial (F : A×ℝ → E) (z : A×ℝ) : E :=
  deriv (fun τ => F (z.1,τ)) z.2

theorem lastParameterPartial_eq_fderiv {F : A×ℝ → E} {z : A×ℝ}
    (hf : DifferentiableAt ℝ F z) :
    lastParameterPartial F z=fderiv ℝ F z (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

theorem lastParameterPartial_contDiffAt {F : A×ℝ → E} {z : A×ℝ} (N : ℕ)
    (hf : ContDiffAt ℝ (N+1) F z) : ContDiffAt ℝ N (lastParameterPartial F) z := by
  have he : lastParameterPartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (0,1)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact lastParameterPartial_eq_fderiv (hx.differentiableAt (by simp))
  exact ((hf.fderiv_right (m := N) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

omit [NormedSpace ℝ P] in
theorem lastParameterPartial_locally_even {F : (ℝ×P)×ℝ → E}
    (he : (fun z : (ℝ×P)×ℝ => F ((-z.1.1,z.1.2),z.2)) =ᶠ[𝓝 0] F) :
    (fun z : (ℝ×P)×ℝ => lastParameterPartial F ((-z.1.1,z.1.2),z.2)) =ᶠ[𝓝 0]
      lastParameterPartial F := by
  filter_upwards [eventually_eventually_nhds.mpr he] with z hz
  have ht : Tendsto (fun τ : ℝ => (z.1,τ)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk continuousAt_id
  have hh : (fun τ => F ((-z.1.1,z.1.2),τ)) =ᶠ[𝓝 z.2]
      (fun τ => F (z.1,τ)) := ht.eventually hz
  exact hh.deriv_eq

/-- The actual derivative in the last parameter has a common even Taylor
remainder for all nearby values of both auxiliary parameter coordinates. -/
theorem locally_even_sqrt_uniform_value_remainder {F : (ℝ×P)×ℝ → E}
    (hF : ContDiffAt ℝ 4 F 0)
    (he : (fun z : (ℝ×P)×ℝ => F ((-z.1.1,z.1.2),z.2)) =ᶠ[𝓝 0] F) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : P×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖F ((Real.sqrt ρ,p.1),p.2)-F ((0,p.1),p.2)-
        ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t => F ((t,p.1),p.2)) 0)‖ ≤ C*ρ^2 := by
  let γ : ℝ×(P×ℝ) → (ℝ×P)×ℝ := fun z => ((z.1,z.2.1),z.2.2)
  have hγ : ContDiffAt ℝ 4 γ 0 :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  have hγ0 : γ 0=0 := rfl
  have hc : ContDiffAt ℝ 4 (fun z => F (γ z)) 0 := by
    rw [←hγ0] at hF
    exact hF.comp 0 hγ
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := hγ.continuousAt.tendsto
  exact locally_even_sqrt_uniform_remainder hc (he.comp_tendsto ht)

theorem locally_even_sqrt_uniform_central_remainder {F : (ℝ×P)×ℝ → E}
    (hF : ContDiffAt ℝ 5 F 0)
    (he : (fun z : (ℝ×P)×ℝ => F ((-z.1.1,z.1.2),z.2)) =ᶠ[𝓝 0] F) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : P×ℝ, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖lastParameterPartial F ((Real.sqrt ρ,p.1),p.2)-lastParameterPartial F ((0,p.1),p.2)-
        ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t => lastParameterPartial F ((t,p.1),p.2)) 0)‖ ≤ C*ρ^2 := by
  let γ : ℝ×(P×ℝ) → (ℝ×P)×ℝ := fun z => ((z.1,z.2.1),z.2.2)
  have hγ : ContDiffAt ℝ 4 γ 0 :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  have hγ0 : γ 0=0 := rfl
  have hc : ContDiffAt ℝ 4 (fun z => lastParameterPartial F (γ z)) 0 := by
    have hh := lastParameterPartial_contDiffAt 4 hF
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hev := lastParameterPartial_locally_even he
  have hge : (fun z : ℝ×(P×ℝ) => lastParameterPartial F (γ (-z.1,z.2))) =ᶠ[𝓝 0]
      (fun z => lastParameterPartial F (γ z)) := by
    have ht : Tendsto γ (𝓝 0) (𝓝 0) := by simpa only [hγ0] using hγ.continuousAt.tendsto
    exact ht.eventually hev
  exact locally_even_sqrt_uniform_remainder hc hge

end RadialPower

#print axioms RadialPower.lastParameterPartial_eq_fderiv
#print axioms RadialPower.lastParameterPartial_contDiffAt
#print axioms RadialPower.lastParameterPartial_locally_even
#print axioms RadialPower.locally_even_sqrt_uniform_value_remainder
#print axioms RadialPower.locally_even_sqrt_uniform_central_remainder
