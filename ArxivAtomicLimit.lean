import ArxivConcentration
import LeastEnergyActualPositiveQuotient

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.LeastEnergy.Actual
open scoped Topology BigOperators
namespace PlanarArxiv

/-- Test-function definition on the closed domain for the two energy measures. -/
def CommonAtomicLimit (D : Domain) {p q : ℕ → ℝ}
    (S : ∀ n, Solution D (p n) (q n)) (j : ℕ → ℕ)
    {k : ℕ} (a : Fin k → Plane) (θ : Fin k → ℝ) : Prop :=
  ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure D.region) →
    Tendsto (fun n => P (p (j n)) (q (j n)) *
      ∫ x in D.region, ψ x * ((S (j n)).u x)^(q (j n)+1))
      atTop (𝓝 (∑ i, θ i*ψ (a i))) ∧
    Tendsto (fun n => P (p (j n)) (q (j n)) *
      ∫ x in D.region, ψ x * ((S (j n)).v x)^(p (j n)+1))
      atTop (𝓝 (∑ i, θ i*ψ (a i)))

/-- Open analytic target from 1.1 and 2.6–2.8. All configurations and weights are
    quantified after choosing a subsequence. The compact interior set precedes
    both exponent sequences and their solutions. -/
def BoundedEnergyConcentration (D : Domain) : Prop :=
  ∃ K : Set Plane, IsCompact K ∧ K ⊆ D.region ∧
    ∀ p q : ℕ → ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
    ∀ S : ∀ n, Solution D (p n) (q n),
    BddAbove (range (fun n => P (p n) (q n)*solutionEnergy (S n))) →
    ∀ j : ℕ → ℕ, StrictMono j → ∃ l : ℕ → ℕ, StrictMono l ∧
      ∃ k : ℕ, 0<k ∧ ∃ a : Fin k → Plane, Function.Injective a ∧
        (∀ i, a i ∈ K) ∧ ∃ θ : Fin k → ℝ, (∀ i, atomMass ≤ θ i) ∧
        CommonAtomicLimit D S (j ∘ l) a θ

/-- The 16πe threshold on an actual PDE sequence, given the measure limit and
    the integration-by-parts identity. Convergence of the energy is derived. -/
theorem peak_count_of_atomic_limit {D : Domain} {p q : ℕ → ℝ}
    (S : ∀ n, Solution D (p n) (q n)) {j : ℕ → ℕ} (hj : StrictMono j)
    {k : ℕ} (hk : 0<k) {a : Fin k → Plane} {θ : Fin k → ℝ}
    (hμ : CommonAtomicLimit D S j a θ) (hθ : ∀ i, atomMass≤θ i)
    (hE : ∀ᶠ n in atTop, solutionEnergy (S n) = ∫ x in D.region, ((S n).v x)^(p n+1))
    {L : ℝ} (hL : L<2*atomMass)
    (hbound : ∀ᶠ n in atTop, P (p n) (q n)*solutionEnergy (S n) ≤ L) :
    k=1 ∧ Tendsto (fun n => P (p (j n)) (q (j n))*solutionEnergy (S (j n)))
      atTop (𝓝 (∑ i, θ i)) := by
  have hmass := (hμ (fun _ => 1) continuousOn_const).2
  simp only [one_mul,mul_one] at hmass
  have hseq : Tendsto (fun n => P (p (j n)) (q (j n))*solutionEnergy (S (j n)))
      atTop (𝓝 (∑ i, θ i)) := by
    apply hmass.congr'
    filter_upwards [hj.tendsto_atTop.eventually hE] with n hn
    rw [hn]
  have hle : ∑ i, θ i ≤ L := le_of_tendsto hseq (hj.tendsto_atTop.eventually hbound)
  exact ⟨single_peak_below_threshold hk θ hθ (hle.trans_lt hL),hseq⟩
end PlanarArxiv
