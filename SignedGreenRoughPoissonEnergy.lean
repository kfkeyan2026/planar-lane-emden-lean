import ProjectionPoissonEnergyNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal

namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A bounded source on the actual bounded domain has genuine L2 membership,
without continuity or any derivative assumption. -/
theorem linfty_memLp_two_on_bounded {Ω : Set V} (hΩb : Bornology.IsBounded Ω)
    {f : V → ℝ} (hf : MemLp f ∞ (volume.restrict Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  have hfin : volume Ω < ∞ :=
    (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  exact hf.mono_exponent le_top

/-- Actual variational Dirichlet existence for every L2 scalar forcing. The
forcing functional is constructed from its literal integral and bounded by
the genuine Poincare inequality. -/
theorem l2_poisson_exists_unique {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f : V → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : V → ℝ, IsH01Poisson Ω f u ∧
      ∀ v : V → ℝ, IsH01Poisson Ω f v → u =ᵐ[volume.restrict Ω] v := by
  obtain ⟨A,hA,hAb⟩ := exists_h01_poincare_and_w12_bound hΩ hΩb
  let rhs : (V → ℝ) → ℝ := fun v => ∫ x in Ω, f x*v x
  obtain ⟨u,hu⟩ := DeGiorgi.weakProblem_exists (by norm_num : 2 ≤ (2 : ℕ)) hΩ hΩb
    (identityCoeff Ω) rhs (by
      intro v w hv hw
      have hiv := hf.integrable_mul hv.1.someWitness.memLp
      have hiw := hf.integrable_mul hw.1.someWitness.memLp
      dsimp [rhs]
      simp_rw [mul_add]
      exact integral_add hiv hiw) (by
      intro c v _
      dsimp [rhs]
      simp_rw [show ∀ x, f x*(c*v x)=c*(f x*v x) from fun x => by ring]
      exact integral_const_mul _ _) (by
      refine ⟨A*l2Size Ω f, mul_nonneg hA.le (l2Size_nonneg _ _), ?_⟩
      intro v hv wv
      have hcs : |∫ x in Ω, f x*v x| ≤ l2Size Ω f*l2Size Ω v := by
        rw [← scalar_L2_pairing hf wv.memLp]
        simpa only [l2Size,Lp.norm_toLp] using
          abs_real_inner_le_norm (hf.toLp f) (wv.memLp.toLp v)
      have hh := hcs.trans (mul_le_mul_of_nonneg_left (hAb v hv wv).1
        (l2Size_nonneg Ω f))
      dsimp [rhs]
      rw [← DeGiorgi.norm_gradLpOfWitness_eq wv]
      nlinarith)
  have hpu : IsH01Poisson Ω f u := by
    refine ⟨hu.1, ?_⟩
    intro wu v hv wv
    refine ⟨hf.integrable_mul wv.memLp, ?_⟩
    have heq := hu.2 wu v hv wv
    simpa only [identityCoeff_bilinear,rhs] using heq
  exact ⟨u,hpu,fun v hv => hpu.ae_unique hΩ hΩb hv⟩

/-- For actual L-infinity forcing, existence, a.e. uniqueness and a common
original-domain W1 energy estimate hold. The input size is an a.e. bound. -/
theorem linfty_poisson_exists_uniform_energy {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ C > 0, ∀ f : V → ℝ, MemLp f ∞ (volume.restrict Ω) →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂volume.restrict Ω, |f x| ≤ M) →
      ∃ u : V → ℝ, IsH01Poisson Ω f u ∧
        (∀ w : DeGiorgi.MemW1pWitness 2 u Ω, w12Size w ≤ C*M) ∧
        ∀ v : V → ℝ, IsH01Poisson Ω f v → u =ᵐ[volume.restrict Ω] v := by
  obtain ⟨A,hA,hAb⟩ := isH01Poisson_uniform_w12Size_le hΩ hΩb
  have hone : MemLp (fun _ : V => (1 : ℝ)) 2 (volume.restrict Ω) :=
    continuous_memLp_two_bounded hΩ hΩb continuous_const
  let B := l2Size Ω (fun _ : V => (1 : ℝ)) + 1
  have hB : 0 < B := by dsimp [B]; linarith [l2Size_nonneg Ω (fun _ : V => (1 : ℝ))]
  refine ⟨A*B, mul_pos hA hB, ?_⟩
  intro f hf M hM hb
  have hf2 := linfty_memLp_two_on_bounded hΩb hf
  obtain ⟨u,hu,he⟩ := l2_poisson_exists_unique hΩ hΩb hf2
  refine ⟨u,hu,?_,he⟩
  intro w
  have hfB : l2Size Ω f ≤ B*M := by
    have hh := l2Size_le_mul hf2 hone (show ∀ᵐ x ∂volume.restrict Ω,
        ‖f x‖ ≤ M*‖(1 : ℝ)‖ by simpa only [Real.norm_eq_abs,abs_one,mul_one] using hb)
    dsimp [B]
    nlinarith
  exact (hAb f u hf2 hu w).trans
    ((mul_le_mul_of_nonneg_left hfB hA.le).trans_eq (by ring))

end RadialPower.SignedGreen
