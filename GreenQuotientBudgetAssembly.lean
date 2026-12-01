import GreenQuotientActualTrial
import GreenQuotientAsymptotics

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem quotient_source_exponent {p : ℝ} (hp : 2 ≤ p) :
    1 ≤ ENNReal.ofReal ((p+1)/p) := by
  apply ENNReal.one_le_ofReal.mpr
  exact (le_div_iff₀ (by linarith : 0 < p)).mpr (by linarith)

theorem quotient_target_exponent {q : ℝ} (hq : 2 ≤ q) :
    1 ≤ ENNReal.ofReal (q+1) := ENNReal.one_le_ofReal.mpr (by linarith)

theorem quotient_sigma_identity {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    1/(p+1)+1/(q+1) = 1-1/((p+1)/p)+1/(q+1) := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith)
  have hp1 : p+1 ≠ 0 := ne_of_gt (by linarith)
  have hq1 : q+1 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

/-- The literal original exponent-dependent quotient, over the complete Lr
source space. The proof arguments merely certify its parameter domain. -/
def pdeGreenQuotient {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) : ℝ :=
  letI : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  letI : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  greenQuotient hΩ hb hg (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))

/-- The remaining analytic input is the sharp bounded-source operator
estimate. All full-Lr completion, Dirichlet identity, nonzero trial, quotient
and uniform logarithmic algebra are supplied here. -/
theorem pdeGreenQuotient_budget_of_sharp_operator {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {c : E} {D R : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hinside : closedBall c (4*R) ⊆ Ω) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      letI : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
      letI : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
      let σ := 1/(p+1)+1/(q+1)
      (∀f : Lp ℝ ∞ (volume.restrict Ω),
        ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal (q+1)) f‖ ≤
          ((Real.pi*D^2*Real.Gamma (1+1/σ))^σ/(4*Real.pi)) *
            ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal ((p+1)/p)) f‖) →
      0 < pdeGreenQuotient hΩ hb hg p q hp hq ∧
      |Real.log (pdeGreenQuotient hΩ hb hg p q hp hq/(4*Real.pi*Real.exp 1*σ))| ≤
        C*σ*Real.log (Real.exp 1/σ) := by
  obtain ⟨C,hC,hbudget⟩ := quotient_log_budget_from_bounds
    (by positivity : 0 < Real.pi*D^2) (by positivity : 0 < Real.pi*R^2)
  refine ⟨C,hC,?_⟩
  intro p q hp hq
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  dsimp only
  intro hbound
  let σ := 1/(p+1)+1/(q+1)
  obtain ⟨hσ,hσu⟩ := exponent_sigma_bounds hp hq
  have hΓ : 0 < Real.Gamma (1+1/σ) := Real.Gamma_pos_of_pos (by dsimp [σ]; positivity)
  have hK : 0 < (Real.pi*D^2*Real.Gamma (1+1/σ))^σ/(4*Real.pi) := by positivity
  have hbound' : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal (q+1)) f‖ ≤
        C*‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal ((p+1)/p)) f‖ :=
    ⟨_,hbound⟩
  have hsr : 1 ≤ (p+1)/p := ENNReal.one_le_ofReal.mp (quotient_source_exponent hp)
  have hss : 1 ≤ q+1 := by linarith
  obtain ⟨⟨f,hf⟩,hupp⟩ := greenQuotient_actual_trial_upper hΩ hb hg hR hsr hss
    hσ (quotient_sigma_identity hp hq) hinside hbound'
  have hlower := greenQuotient_lower hΩ hb hg (ENNReal.ofReal ((p+1)/p))
    (ENNReal.ofReal (q+1)) ENNReal.ofReal_ne_top hK hbound hf
  have hid : 1/((Real.pi*D^2*Real.Gamma (1+1/σ))^σ/(4*Real.pi)) =
      4*Real.pi/(Real.pi*D^2*Real.Gamma (1+1/σ))^σ := by field_simp
  rw [hid] at hlower
  have hS : 0 < pdeGreenQuotient hΩ hb hg p q hp hq :=
    lt_of_lt_of_le (by positivity) hlower
  exact ⟨hS,hbudget hσ hσu hS hlower hupp⟩

end PlanarPDE.GreenQuotient
