import TransportActualMovingTail

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

theorem fixed_coordinate_pair_deriv_bound
    (f g : (ℝ × (ℝ × ℝ)) → ℝ) (p κ s : ℝ) (B : ℝ)
    (hf : DifferentiableAt ℝ f (p,(κ,s)))
    (hg : DifferentiableAt ℝ g (p,(κ,s)))
    (hB : ‖fderiv ℝ f (p,(κ,s))‖ + ‖fderiv ℝ g (p,(κ,s))‖ ≤ B) :
    ‖deriv (fun τ => (f (p,(κ,τ)),g (p,(κ,τ)))) s‖ ≤ B := by
  have hc : HasDerivAt (fun τ : ℝ => (p,(κ,τ))) (0,(0,1)) s :=
    (hasDerivAt_const s p).prodMk ((hasDerivAt_const s κ).prodMk (hasDerivAt_id s))
  have hdf := hf.hasFDerivAt.comp_hasDerivAt s hc
  have hdg := hg.hasFDerivAt.comp_hasDerivAt s hc
  have hh := hdf.prodMk hdg
  have hn : ‖((0,(0,1)) : ℝ × (ℝ × ℝ))‖ = 1 := by norm_num [Prod.norm_def]
  have hfB := (fderiv ℝ f (p,(κ,s))).le_opNorm (0,(0,1))
  have hgB := (fderiv ℝ g (p,(κ,s))).le_opNorm (0,(0,1))
  rw [hn,mul_one] at hfB hgB
  rw [show deriv (fun τ => (f (p,(κ,τ)),g (p,(κ,τ)))) s =
      ((fderiv ℝ f (p,(κ,s))) (0,(0,1)),(fderiv ℝ g (p,(κ,s))) (0,(0,1))) from hh.deriv,
    Prod.norm_def]
  exact max_le (hfB.trans (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hB))
    (hgB.trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hB))

/-- The true moving-tail derivative has the required power decay, with
one constant before every physical parameter and every moving curve. -/
theorem ExpansionParameterInterval.uniform_moving_value_tail_bound
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧
    ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
    ∀ σ r : ℝ → ℝ, ∀ σ' γ : ℝ,
      σ 0 = s → HasDerivAt σ σ' 0 → HasDerivAt r (γ*r 0) 0 → 1 ≤ r 0 →
      ∃ D : ℝ × ℝ,
        HasDerivAt (fun t => (originalValueTailU (p,(κ,σ t)) (r t),
          originalValueTailV (p,(κ,σ t)) (r t))) D 0 ∧
        ‖D‖ ≤ C*(|γ|+|σ'|)*(r 0)^(2-m) := by
  obtain ⟨P₀,hP₀,hmove⟩ := ExpansionParameterInterval.uniform_actual_moving_value_tail hJ hk₀
  obtain ⟨P₁,C,hP₁,hC,hjets⟩ := hJ.uniform_original_tail_parameter_jets hk₀ hk hm 1
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p hp κ hκ s hs σ r σ' γ hσ0 hσ hr hr1
  have hr0 : 0 < r 0 := zero_lt_one.trans_le hr1
  have hd := hmove p ((le_max_left _ _).trans hp) κ hκ s hs σ r σ' (γ*r 0) hσ0 hσ hr hr0
  have hj := (hjets p κ s ((le_max_right _ _).trans hp) hκ hs).2.2.2 (r 0) hr1
  have hrad := (hj.2.2.2.2 0 (by omega)).2
  simp only [norm_iteratedFDeriv_zero] at hrad
  have hpar := (hj.2.2.2.2 1 le_rfl).1
  simp only [norm_iteratedFDeriv_one] at hpar
  have hsB := fixed_coordinate_pair_deriv_bound
    (fun y => originalValueTailU y (r 0)) (fun y => originalValueTailV y (r 0)) p κ s _
    (hj.1.differentiableAt (by norm_num)) (hj.2.1.differentiableAt (by norm_num)) hpar
  have hrB : ‖(originalRadialTailU (p,(κ,s)) (r 0),originalRadialTailV (p,(κ,s)) (r 0))‖ ≤
      C*(r 0)^(1-m) := by
    rw [Prod.norm_def]
    exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans hrad
  refine ⟨_,hd,?_⟩
  calc
    _ ≤ ‖(γ*r 0) • (originalRadialTailU (p,(κ,s)) (r 0),originalRadialTailV (p,(κ,s)) (r 0))‖ +
        ‖σ' • deriv (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
          originalValueTailV (p,(κ,τ)) (r 0))) s‖ := norm_add_le _ _
    _ = |γ| *r 0*‖(originalRadialTailU (p,(κ,s)) (r 0),originalRadialTailV (p,(κ,s)) (r 0))‖ +
        |σ'| *‖deriv (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
          originalValueTailV (p,(κ,τ)) (r 0))) s‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos hr0]
    _ ≤ |γ| *r 0*(C*(r 0)^(1-m)) + |σ'| *(C*(r 0)^(2-m)) :=
      add_le_add (mul_le_mul_of_nonneg_left hrB (mul_nonneg (abs_nonneg _) hr0.le))
        (mul_le_mul_of_nonneg_left hsB (abs_nonneg _))
    _ = C*(|γ|+|σ'|)*(r 0)^(2-m) := by
      rw [show (2:ℝ)-m=(1-m)+1 by ring,Real.rpow_add_one hr0.ne']
      ring

end RadialPower.Transport
