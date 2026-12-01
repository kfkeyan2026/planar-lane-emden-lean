import ArxivAtomicLimit

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory PlanarPDE PlanarPDE.LeastEnergy.Actual
open scoped Topology BigOperators
namespace PlanarArxiv

/-- The normalization chosen in Lemma 5.15 satisfies both exact prefactors. -/
theorem core_prefactors {p q B : ℝ} (hp : 0<p) (hq : 0<q) (hB : 0<B) :
    let A := (q/p)^(1/(q+1)) * B^((p+1)/(q+1))
    let δ := Real.sqrt (A/(q*B^p))
    0<A ∧ 0<δ ∧ δ^2*q*B^p/A=1 ∧ δ^2*p*A^q/B=1 := by
  let A := (q/p)^(1/(q+1)) * B^((p+1)/(q+1))
  have hqp := div_pos hq hp
  have hA : 0<A := mul_pos (Real.rpow_pos_of_pos hqp _) (Real.rpow_pos_of_pos hB _)
  have hb := Real.rpow_pos_of_pos hB p
  have hsq := div_pos hA (mul_pos hq hb)
  refine ⟨hA,Real.sqrt_pos.2 hsq,?_,?_⟩
  · change (Real.sqrt (A/(q*B^p)))^2*q*B^p/A=1
    rw [Real.sq_sqrt hsq.le]
    field_simp
  · have hpow : A^(q+1)=(q/p)*B^(p+1) := by
      dsimp only [A]
      rw [Real.mul_rpow (Real.rpow_nonneg hqp.le _) (Real.rpow_nonneg hB.le _),
        ← Real.rpow_mul hqp.le, ← Real.rpow_mul hB.le,
        div_mul_cancel₀ _ (by linarith : q+1≠0), div_mul_cancel₀ _ (by linarith : q+1≠0),
        Real.rpow_one]
    rw [Real.rpow_add_one hA.ne',Real.rpow_add_one hB.ne'] at hpow
    change (Real.sqrt (A/(q*B^p)))^2*p*A^q/B=1
    rw [Real.sq_sqrt hsq.le]
    field_simp at hpow ⊢
    nlinarith only [hpow]

/-- Center value and derivative of the actual second rescaled component. -/
theorem core_maximum_jet (v : Plane → ℝ) {ξ : Plane} {p δ : ℝ}
    (hp : 0<p) (hB : 0<v ξ) (hξ : IsLocalMax v ξ) :
    let V := fun y : Plane => p*(v (ξ+δ • y)/v ξ-1)
    V 0=0 ∧ fderiv ℝ V 0=0 := by
  have hlim : Tendsto (fun y : Plane => ξ+δ • y) (𝓝 0) (𝓝 ξ) := by
    simpa [ContinuousAt] using
      (show Continuous (fun y : Plane => ξ+δ • y) by fun_prop).continuousAt (x:=0)
  have hmax : IsLocalMax (fun y : Plane => p*(v (ξ+δ • y)/v ξ-1)) 0 := by
    filter_upwards [hlim.eventually hξ] with y hy
    simp only [smul_zero,add_zero,div_self hB.ne',sub_self,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr ((div_le_one hB).mpr hy))
  exact ⟨by simp [hB.ne'],hmax.fderiv_eq_zero⟩

/-- Last clause of 5.16 for every extracted configuration with quantized atoms. -/
theorem count_of_quantized_energy {D : Domain} {p q : ℕ → ℝ}
    (S : ∀ n, Solution D (p n) (q n)) {j : ℕ → ℕ} (hj : StrictMono j)
    {k k₀ : ℕ} {a : Fin k → Plane}
    (hμ : CommonAtomicLimit D S j a (fun _ => atomMass))
    (hE : ∀ᶠ n in atTop, solutionEnergy (S n)=∫ x in D.region, ((S n).v x)^(p n+1))
    (hlim : Tendsto (fun n => P (p n) (q n)*solutionEnergy (S n)) atTop (𝓝 (k₀*atomMass))) :
    k=k₀ := by
  have hmass := (hμ (fun _ => 1) continuousOn_const).2
  simp only [one_mul,mul_one,Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hmass
  have hseq : Tendsto (fun n => P (p (j n)) (q (j n))*solutionEnergy (S (j n)))
      atTop (𝓝 ((k:ℝ)*atomMass)) := by
    apply hmass.congr'
    filter_upwards [hj.tendsto_atTop.eventually hE] with n hn
    rw [hn]
  have heq := tendsto_nhds_unique hseq (hlim.comp hj.tendsto_atTop)
  exact_mod_cast mul_right_cancel₀ atomMass_pos.ne' heq

end PlanarArxiv
