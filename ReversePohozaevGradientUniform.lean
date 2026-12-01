import ReversePohozaevNewtonGradientAsymptotics

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_poisson_gradient_uniform_at_infinity {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀x,0≤f x) (hP : ∀x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x=>Real.exp (u x)))
    {A b : ℝ} (hA : 0≤A) (hb : 2<b) (hdec : ∀y,f y≤A/(1+‖y‖)^b) :
    ∀ε:ℝ,0<ε→∃R:ℝ,0<R ∧ ∀x:E,R≤‖x‖→
      ‖‖x‖ • DeGiorgi.smoothGradField u x +
        ((∫y,f y)/(2*Real.pi)) • (‖x‖⁻¹ • x)‖<ε := by
  intro ε hε
  have he := NormedAddGroup.tendsto_nhds_zero.mp
    (actual_poisson_gradient_asymptotics hu hf hi hn hP hei hA hb hdec) ε hε
  rw [←Metric.cobounded_eq_cocompact] at he
  obtain ⟨R,-,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨max R 1,lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _),?_⟩
  intro x hx
  exact hR (le_trans (le_max_left _ _) hx)

end RadialPower.ReversePohozaev

