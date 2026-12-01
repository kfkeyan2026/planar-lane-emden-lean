import FiniteExpansionWeakIntegralJets
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact differentiation of the integral after any smooth local curve.
The finite Faà di Bruno sum reduces every term to a fixed-direction jet,
so no new operator-valued measurability or curve-wise majorant is assumed. -/
theorem iteratedDeriv_composed_integral_of_directional_dominated_jets
    (μ : Measure α) (N : ℕ) {s : Set H} (hs : IsOpen s) (hc : Convex ℝ s)
    (F : H → α → E)
    (hF : ∀ a, ContDiffOn ℝ (N+1) (fun x => F x a) s)
    (hA : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      Integrable (fun a => iteratedFDeriv ℝ n (fun y => F y a) x v) μ)
    (bound : ℕ → α → ℝ)
    (hi : ∀ n ≤ N+1, Integrable (bound n) μ)
    (hb : ∀ n ≤ N+1, ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y a) x‖ ≤ bound n a)
    {γ : ℝ → H} {x : ℝ} (hγ : ContDiffAt ℝ N γ x) (hx : γ x ∈ s)
    {n : ℕ} (hn : n ≤ N) :
    Integrable (fun a => iteratedDeriv n (fun t => F (γ t) a) x) μ ∧
    iteratedDeriv n (fun t => ∫ a, F (γ t) a ∂μ) x=
      ∫ a, iteratedDeriv n (fun t => F (γ t) a) x ∂μ := by
  classical
  let J : OrderedFinpartition n → α → E := fun c a =>
    iteratedFDeriv ℝ c.length (fun y => F y a) (γ x)
      (fun j => iteratedDeriv (c.partSize j) γ x)
  have hJi (c : OrderedFinpartition n) : Integrable (J c) μ :=
    hA c.length (c.length_le.trans hn) (γ x) hx _
  have he (a : α) : iteratedDeriv n (fun t => F (γ t) a) x=∑ c, J c a := by
    have hfa : ContDiffAt ℝ N (fun y => F y a) (γ x) :=
      ((hF a).of_le (by exact_mod_cast (Nat.le_succ N)) (γ x) hx).contDiffAt (hs.mem_nhds hx)
    exact iteratedDeriv_vcomp_eq_sum_orderedFinpartition hfa hγ (by exact_mod_cast hn)
  have hsumI : Integrable (fun a => ∑ c, J c a) μ := integrable_finsetSum _ (fun c _ => hJi c)
  refine ⟨hsumI.congr (Eventually.of_forall (fun a => (he a).symm)),?_⟩
  have hInt : ContDiffAt ℝ N (fun y => ∫ a, F y a ∂μ) (γ x) :=
    (contDiffOn_integral_of_directional_dominated_jets μ N hs hc F hF hA bound hi hb)
      (γ x) hx |>.contDiffAt (hs.mem_nhds hx)
  change iteratedDeriv n ((fun y => ∫ a, F y a ∂μ) ∘ γ) x=_
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hInt hγ (by exact_mod_cast hn)]
  calc
    _ = ∑ c : OrderedFinpartition n, ∫ a, J c a ∂μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact iteratedFDeriv_integral_of_directional_dominated_jets μ N hs hc F hF hA
        bound hi hb (c.length_le.trans hn) hx _
    _ = ∫ a, ∑ c : OrderedFinpartition n, J c a ∂μ :=
      (integral_finsetSum _ (fun c _ => hJi c)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (fun a => (he a).symm))

end RadialPower

#print axioms RadialPower.iteratedDeriv_composed_integral_of_directional_dominated_jets
