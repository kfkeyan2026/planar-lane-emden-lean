import EnergyBoundarySourceBudget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Filter
open scoped Topology
namespace PlanarArxiv.Concentration
open PlanarPDE.EnergyBoundary

/-- The existing Holder source budget remains valid for zero local energy;
this avoids introducing positivity of a particular observation-set volume. -/
theorem source_budget_nonneg_energy {P C V e b S : ℝ}
    (hP : 0 < P) (hC : 0 < C) (hV : 0 < V) (hI : 0 ≤ e) (hb : 0 < b)
    (hPb : P ≤ 2*(b+1)) (hPI : P*e ≤ C)
    (hS : S ≤ V^(1/(b+1))*e^(b/(b+1))) :
    P*S ≤ sourceBudget C V b := by
  rcases eq_or_lt_of_le hI with he|hi
  · have hI0 : e=0 := he.symm
    rw [hI0,Real.zero_rpow (ne_of_gt (div_pos hb (by linarith))),mul_zero] at hS
    exact (mul_nonpos_of_nonneg_of_nonpos hP.le hS).trans
      (by unfold sourceBudget; positivity)
  · exact source_budget_pointwise hP hC hV hi hb hPb hPI hS

/-- A local same-function power squeeze identifies the source atom with the
energy atom when the peak tends to one. Only the actual local energy and
source limits are used; the Holder upper factor is controlled by the original
harmonic scale and no exponent-ratio bound is imposed. -/
theorem local_power_mass_squeeze (s b e J M : ℕ → ℝ) {V θ η : ℝ}
    (hV : 0 < V) (hθ : 0 < θ) (hs : ∀ n, 0 < s n) (hb : ∀ n, 0 < b n)
    (hbt : Tendsto b atTop atTop) (hI : ∀ n, 0 ≤ e n)
    (hsb : ∀ n, s n ≤ 2*(b n+1))
    (hlo : ∀ n, e n ≤ M n*J n)
    (hhi : ∀ n, J n ≤ V^(1/(b n+1))*(e n)^(b n/(b n+1)))
    (hMt : Tendsto M atTop (𝓝 1))
    (hIt : Tendsto (fun n => s n*e n) atTop (𝓝 θ))
    (hJt : Tendsto (fun n => s n*J n) atTop (𝓝 η)) : η=θ := by
  have hlow : θ ≤ η := by
    have ht : Tendsto (fun n => M n*(s n*J n)) atTop (𝓝 η) := by
      simpa only [one_mul] using hMt.mul hJt
    exact le_of_tendsto_of_tendsto' hIt ht (fun n => by
      have hh := mul_le_mul_of_nonneg_left (hlo n) (hs n).le
      nlinarith)
  have hupper : η ≤ θ := by
    by_contra! hlt
    let C : ℝ := (θ+η)/2
    have hC : 0 < C := by dsimp [C]; linarith
    have hθC : θ < C := by dsimp [C]; linarith
    have hCη : C < η := by dsimp [C]; linarith
    have hbnd : ∀ᶠ n in atTop, s n*J n ≤ sourceBudget C V (b n) := by
      filter_upwards [hIt.eventually (gt_mem_nhds hθC)] with n hn
      exact source_budget_nonneg_energy (hs n) hC hV (hI n) (hb n) (hsb n) hn.le (hhi n)
    have hbudget := source_budget_tendsto hb hbt hC hV
    have hh : η ≤ C := le_of_tendsto_of_tendsto hJt hbudget hbnd
    linarith
  exact le_antisymm hupper hlow

end PlanarArxiv.Concentration

