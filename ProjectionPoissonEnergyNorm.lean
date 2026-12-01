import ProjectionH01PoincareNorm
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity

/-- The actual variational equation and Poincare inequality control the
full original-domain W1 norm by the true L2 forcing norm. -/
theorem isH01Poisson_uniform_w12Size_le {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f u : Plane → ℝ),
      MemLp f 2 (volume.restrict Ω) → IsH01Poisson Ω f u →
      ∀ w : DeGiorgi.MemW1pWitness 2 u Ω,
        w12Size w ≤ C*l2Size Ω f := by
  obtain ⟨A,hA,hAb⟩ := exists_h01_poincare_and_w12_bound hΩ hΩb
  refine ⟨(A+2)*A,by positivity,?_⟩
  intro f u hf hu w
  obtain ⟨hp,hw⟩ := hAb u hu.1 w
  have he : ‖DeGiorgi.gradLpOfWitness w‖^2 = ∫ x in Ω,f x*u x := by
    rw [← real_inner_self_eq_norm_sq,gradient_L2_pairing]
    exact (hu.2 w u hu.1 w).2
  have hcs : |∫ x in Ω,f x*u x| ≤ l2Size Ω f*l2Size Ω u := by
    rw [← scalar_L2_pairing hf w.memLp]
    simpa only [l2Size,Lp.norm_toLp] using
      abs_real_inner_le_norm (hf.toLp f) (w.memLp.toLp u)
  have hb : ‖DeGiorgi.gradLpOfWitness w‖^2 ≤
      l2Size Ω f*(A*‖DeGiorgi.gradLpOfWitness w‖) :=
    (he.le.trans (le_abs_self _)).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hp (l2Size_nonneg Ω f)))
  have hg : ‖DeGiorgi.gradLpOfWitness w‖ ≤ A*l2Size Ω f := by
    by_cases hz : ‖DeGiorgi.gradLpOfWitness w‖=0
    · rw [hz]
      exact mul_nonneg hA.le (l2Size_nonneg Ω f)
    · have hpos : 0 < ‖DeGiorgi.gradLpOfWitness w‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  exact hw.trans ((mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ A+2)).trans_eq (by ring))

/-- On the bounded domain the actual L2 source norm is controlled by its
pointwise size, with a domain-only constant and no compact support premise. -/
theorem bounded_domain_uniform_l2Size_le {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0 < C ∧ ∀ (f : Plane → ℝ),
      MemLp f 2 (volume.restrict Ω) → ∀ M : ℝ,0 ≤ M →
      (∀ x ∈ Ω,|f x| ≤ M) → l2Size Ω f ≤ C*M := by
  have hone : MemLp (fun _ : Plane => (1 : ℝ)) 2 (volume.restrict Ω) :=
    continuous_memLp_two_bounded hΩ hΩb continuous_const
  let C : ℝ := l2Size Ω (fun _ : Plane => (1 : ℝ))+1
  have hC : 0 < C := by
    have hn := l2Size_nonneg Ω (fun _ : Plane => (1 : ℝ))
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro f hf M hM hb
  have hpoint : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ M*‖(1 : ℝ)‖ := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simpa only [Real.norm_eq_abs,abs_one,mul_one] using hb x hx
  have hh := l2Size_le_mul hf hone hpoint
  calc
    l2Size Ω f ≤ M*l2Size Ω (fun _ : Plane => (1 : ℝ)) := hh
    _ ≤ C*M := by dsimp [C]; nlinarith

/-- A genuine bounded forcing controls every actual Poisson W1 witness. -/
theorem isH01Poisson_uniform_w12Size_of_source_bound {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0 < C ∧ ∀ (f u : Plane → ℝ),
      MemLp f 2 (volume.restrict Ω) → IsH01Poisson Ω f u →
      ∀ M : ℝ,0 ≤ M → (∀ x ∈ Ω,|f x| ≤ M) →
      ∀ w : DeGiorgi.MemW1pWitness 2 u Ω,w12Size w ≤ C*M := by
  obtain ⟨A,hA,hAb⟩ := isH01Poisson_uniform_w12Size_le hΩ hΩb
  obtain ⟨B,hB,hBb⟩ := bounded_domain_uniform_l2Size_le hΩ hΩb
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro f u hf hu M hM hb w
  exact (hAb f u hf hu w).trans
    ((mul_le_mul_of_nonneg_left (hBb f hf M hM hb) hA.le).trans_eq (by ring))

end RadialPower.ProjectionWeak
