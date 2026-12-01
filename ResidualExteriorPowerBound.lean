import ResidualSuperexponential
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The genuine Archon superexponential estimate, applied to both exponents,
absorbs the actual q/p factor uniformly. It controls the ordinary powers and
the true linearized potentials by epsilon^M times an additional exp(-p). -/
theorem uniform_small_pair_powers_potentials {C k₀ k₁ M : ℝ}
    (hC : 0≤C) (hk₀ : 0<k₀) (hM : 0≤M) :
    ∃ P : ℝ, 0<P ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      2≤p ∧ 2≤κ*p ∧ ∀ U V : ℝ, 0≤U → 0≤V → U+V≤C/p →
        U≤1 ∧ V≤1 ∧
        V^p+U^(κ*p)≤(Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) ∧
        p*V^(p-1)+(κ*p)*U^(κ*p-1)≤
          (Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) := by
  let L : ℝ := M/2+2
  obtain ⟨P,hP,hs⟩ := uniform_superexponential C (min k₀ 1) L hC
    (lt_min hk₀ (by norm_num)) (by dsimp [L]; positivity)
  refine ⟨max P (1+k₁),hP.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ
  have hpP : P≤p := (le_max_left _ _).trans hp
  have hVp := hs p 1 hpP (min_le_right _ _)
  have hUp := hs p κ hpP ((min_le_left _ _).trans hκ.1)
  have hp2 : 2≤p := hVp.1
  have hq2 : 2≤κ*p := hUp.2.1
  have hp0 : 0<p := by linarith
  have hk0 : 0<κ := hk₀.trans_le hκ.1
  refine ⟨hp2,hq2,?_⟩
  intro U V hU0 hV0 hsum
  have hUC : U≤C/p := by linarith
  have hVC : V≤C/p := by linarith
  have hU1 : U≤1 := hUC.trans hUp.2.2.2.1
  have hV1 : V≤1 := hVC.trans hVp.2.2.2.1
  have hAV : p*V^(p-1)≤Real.exp (-L*p) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV0 hVC (by linarith)) hp0.le).trans
      (by
        convert! hVp.2.2.2.2 using 1
        simp only [one_mul]
        rfl)
  have hBU : (κ*p)*U^(κ*p-1)≤k₁*Real.exp (-L*p) := by
    calc
      _ = κ*(p*U^(κ*p-1)) := by ring
      _ ≤ κ*Real.exp (-L*p) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU0 hUC (by linarith)) hp0.le).trans
          hUp.2.2.2.2) hk0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ.2 (Real.exp_pos _).le
  have hBexp : 1+k₁≤Real.exp p :=
    ((le_max_right _ _).trans hp).trans (by linarith [Real.add_one_le_exp p])
  have hpotential : p*V^(p-1)+(κ*p)*U^(κ*p-1)≤
      (Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) := by
    calc
      _ ≤ (1+k₁)*Real.exp (-L*p) := by nlinarith
      _ ≤ Real.exp p*Real.exp (-L*p) :=
        mul_le_mul_of_nonneg_right hBexp (Real.exp_pos _).le
      _ ≤ _ := by
        rw [←Real.exp_add,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlam := (concentrationRate_compact_bounds hk₀ hκ).2.2
        have hh := mul_le_mul_of_nonneg_left hlam (mul_nonneg hM hp0.le)
        dsimp [L]
        nlinarith
  have hVpower : V^p≤p*V^(p-1) := by
    have he : V^p≤V^(p-1) := Real.rpow_le_rpow_of_exponent_ge' hV0 hV1
      (by linarith) (by linarith)
    have hn := Real.rpow_nonneg hV0 (p-1)
    nlinarith
  have hUpower : U^(κ*p)≤(κ*p)*U^(κ*p-1) := by
    have he : U^(κ*p)≤U^(κ*p-1) := Real.rpow_le_rpow_of_exponent_ge' hU0 hU1
      (by linarith) (by linarith)
    have hn := Real.rpow_nonneg hU0 (κ*p-1)
    nlinarith
  exact ⟨hU1,hV1,(add_le_add hVpower hUpower).trans hpotential,hpotential⟩

theorem epsilon_exp_remainder_le_inverse_p {p : ℝ} (hp : 0<p) (κ M : ℝ) :
    (Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) ≤
      (Real.exp (-(p*concentrationRate κ)))^M/p := by
  have hpexp : p≤Real.exp p := by linarith [Real.add_one_le_exp p]
  have he : Real.exp (-p)≤1/p := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ Real.exp (-p)*Real.exp p := mul_le_mul_of_nonneg_left hpexp (Real.exp_pos _).le
      _ = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg (Real.exp_pos _).le M)

end RadialPower.Residual
