import FiniteExpansionCentralMomentFinite

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- A fixed-base, fixed-ratio C1 quadratic expansion of all four literal
mass and logarithmic-moment integrals. The second norm contains their actual
initial-parameter derivatives, and the coefficient is the actual corrector integral family. -/
theorem finite_power_moment_C1_quadratic_expansion (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) (κ/ρ) σ,
      HasDerivAt (fun σ => (powerFamily σ).momentTuple)
        ((family s).ratioMomentCentralDerivative hs κ (Real.sqrt ρ)) s ∧
      ‖(powerFamily s).momentTuple-(family s).entireMomentTuple-
        ρ • (family s).correctorMomentTuple hs κ‖+
      ‖deriv (fun σ => (powerFamily σ).momentTuple) s-
        deriv (fun σ => (family σ).entireMomentTuple) s-
        ρ • deriv (correctorMomentFamily family κ) s‖ ≤ C*ρ^2 := by
  change FiniteMass (family s) at hs
  obtain ⟨δv,Cv,hδv,hCv,hvalue⟩ := finite_power_moment_quadratic_expansion family hs hκ
  obtain ⟨δd,Cd,hδd,hCd,hderivative⟩ := (family s).ratioMomentCentral_quadratic_remainder hs κ
  obtain ⟨δf,hδf,hfinite⟩ := finiteMomentFamily_hasDerivAt_from_ratioBranch family hs hκ
  refine ⟨min δv (min δd δf),Cv+Cd,lt_min hδv (lt_min hδd hδf),add_pos hCv hCd,?_⟩
  intro ρ hρ powerFamily
  have hρv : ρ ≤ δv := hρ.2.trans (min_le_left _ _)
  have hρd : ρ ≤ δd := (hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρf : ρ ≤ δf := (hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hfd := hfinite ρ ⟨hρ.1,hρf⟩ powerFamily
  refine ⟨hfd,?_⟩
  have hv := hvalue ρ hρ.1 hρv (powerFamily s)
  have hd := hderivative ρ ⟨hρ.1.le,hρd⟩
  have he := entireMomentFamily_hasDerivAt family hs hκ
  have hc := correctorMomentFamily_hasDerivAt family hs hκ
  rw [hfd.deriv,he.deriv,hc.deriv]
  exact (add_le_add hv hd).trans_eq (by ring)

/-- The same fixed-center C1 expansion, explicitly including actual
integrability of all four finite moment integrands near that center. -/
theorem finite_power_moment_C1_expansion_with_integrability
    (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) (κ/ρ) σ,
      (∀ σ : ℝ, |σ-s| ≤ 1 →
        IntegrableOn (fun r => r*powerSource (1/ρ) ((powerFamily σ).v r)) (Ioi 0) ∧
        IntegrableOn (fun r => r*powerSource (κ/ρ) ((powerFamily σ).u r)) (Ioi 0) ∧
        IntegrableOn (fun r => r*Real.log r*powerSource (1/ρ) ((powerFamily σ).v r)) (Ioi 0) ∧
        IntegrableOn (fun r => r*Real.log r*powerSource (κ/ρ) ((powerFamily σ).u r)) (Ioi 0)) ∧
      HasDerivAt (fun σ => (powerFamily σ).momentTuple)
        ((family s).ratioMomentCentralDerivative hs κ (Real.sqrt ρ)) s ∧
      ‖(powerFamily s).momentTuple-(family s).entireMomentTuple-
        ρ • (family s).correctorMomentTuple hs κ‖+
      ‖deriv (fun σ => (powerFamily σ).momentTuple) s-
        deriv (fun σ => (family σ).entireMomentTuple) s-
        ρ • deriv (correctorMomentFamily family κ) s‖ ≤ C*ρ^2 := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := finite_power_moment_C1_quadratic_expansion family hs hκ
  obtain ⟨ε,hε,hi⟩ := finiteMomentFamily_integrable_near_center s hκ
  refine ⟨min δ ε,C,lt_min hδ hε,hC,?_⟩
  intro ρ hρ powerFamily
  refine ⟨fun σ hσ => hi ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩ σ hσ (powerFamily σ),?_⟩
  exact hb ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩ powerFamily

end RadialPower

#print axioms RadialPower.finite_power_moment_C1_quadratic_expansion
#print axioms RadialPower.finite_power_moment_C1_expansion_with_integrability
