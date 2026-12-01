import OwnMassGreenOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEndpointSource

/-- A convergent scalar preserves uniform convergence to a bounded field.
This lemma applies to the full value/derivative pair, not just values. -/
theorem uniform_smul_limit {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} {f : ℕ→X→Y} {g : X→Y} {c : ℕ→ℝ} {C B : ℝ}
    (hB : 0≤B) (hgb : ∀x∈K,‖g x‖≤B)
    (hf : ∀ε>0,∀ᶠn in atTop,∀x∈K,‖f n x-g x‖<ε)
    (hc : Tendsto c atTop (𝓝 C)) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,‖c n • f n x-C • g x‖<ε := by
  intro ε hε
  have hCp : 0 < |C|+1 := by positivity
  have hBp : 0<B+1 := by linarith
  have hc1 : ∀ᶠn in atTop,|c n-C|<1 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hc) 1 zero_lt_one
  have hcε : ∀ᶠn in atTop,|c n-C|<ε/(2*(B+1)) := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hc) _ (by positivity : 0<ε/(2*(B+1)))
  filter_upwards [hc1,hcε,hf (ε/(2*(|C|+1))) (by positivity)] with n hn1 hnε hfn
  intro x hx
  have hcn : |c n|≤|C|+1 := by
    have ht := abs_add_le (c n-C) C
    rw [sub_add_cancel] at ht
    linarith
  have heq : c n • f n x-C • g x =
      c n • (f n x-g x)+(c n-C) • g x := by module
  rw [heq]
  have hh := norm_add_le (c n • (f n x-g x)) ((c n-C) • g x)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have hb1 : |c n| *‖f n x-g x‖≤(|C|+1)*‖f n x-g x‖ :=
    mul_le_mul_of_nonneg_right hcn (norm_nonneg _)
  have hb2 : |c n-C| *‖g x‖≤|c n-C| *(B+1) :=
    mul_le_mul_of_nonneg_left ((hgb x hx).trans (by linarith)) (abs_nonneg _)
  have hs1 : (|C|+1)*‖f n x-g x‖<ε/2 := by
    have h := (lt_div_iff₀ (by positivity : 0<2*(|C|+1))).mp (hfn x hx)
    nlinarith
  have hs2 : |c n-C| *(B+1)<ε/2 := by
    have h := (lt_div_iff₀ (by positivity : 0<2*(B+1))).mp hnε
    nlinarith
  linarith

end PlanarPDE.GeneralEndpointSource
