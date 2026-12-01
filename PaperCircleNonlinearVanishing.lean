import PaperVectorCircleLimit
import PaperActualCircleBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- One shared scalar estimate serves both radial and translation Pohozaev:
bounded scaled values and vanishing scaled sources force the scaled nonlinear
energy uniformly to zero. -/
theorem scaled_nonlinearEnergy_uniform_vanish
    (p q s : ℕ → ℝ) (u v : ℕ → E → ℝ) (S : Set E)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n) (hs : ∀ n, 0 ≤ s n)
    (hu : ∀ n x, x ∈ S → 0 < u n x) (hv : ∀ n x, x ∈ S → 0 < v n x)
    (hb : ∃ M > 0, ∀ᶠ n in atTop, ∀ x ∈ S, |s n*u n x| ≤ M ∧ |s n*v n x| ≤ M)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      s n*(u n x)^(q n) < ε ∧ s n*(v n x)^(p n) < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |s n^2*nonlinearEnergy (p n) (q n) (u n) (v n) x| < ε := by
  obtain ⟨M,hM,hbound⟩ := hb
  intro ε hε
  have hδ : 0 < ε/(4*M) := div_pos hε (by positivity)
  filter_upwards [hbound,hf (ε/(4*M)) hδ] with n hn hm x hx
  have h := scaled_nonlinearEnergy_bound (hp n) (hq n) (hs n) hM.le hδ.le
    (hu n x hx) (hv n x hx) (hn x hx).1 (hn x hx).2 (hm x hx).1.le (hm x hx).2.le
  apply h.trans_lt
  have he : 2*M*(ε/(4*M))=ε/2 := by field_simp; ring
  rw [he]
  linarith

/-- Uniform disappearance implies disappearance of any fixed constant-weight
circle integral, including the radial weight r². -/
theorem circle_integral_zero_of_uniform_zero (c : ℝ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ, |f n θ| < ε) :
    Tendsto (fun n => ∫ θ in -Real.pi..Real.pi, c*f n θ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := 2*Real.pi*(|c|+1)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < ε/C := div_pos hε hC
  filter_upwards [hf (ε/C) hδ] with n hn
  have hb : ∀ θ, ‖c*f n θ‖ ≤ |c| * (ε/C) := by
    intro θ
    simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left (hn θ).le (abs_nonneg c)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => c*f n θ) (a := -Real.pi) (b := Real.pi) (fun θ _ => hb θ)
  rw [Real.norm_eq_abs,abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi- -Real.pi)] at hi
  rw [Real.dist_eq,sub_zero]
  apply hi.trans_lt
  have hsmall : 2*Real.pi*|c| < C := by dsimp [C]; linarith [Real.pi_pos]
  have hh := mul_lt_mul_of_pos_right hsmall hδ
  have he : C*(ε/C)=ε := mul_div_cancel₀ ε hC.ne'
  rw [he] at hh
  nlinarith

end PlanarArxiv.Concentration
