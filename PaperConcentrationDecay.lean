import CommonConcentrationNearEquality
import CommonConcentrationNormGap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration
open scoped Topology
namespace PlanarArxiv.Concentration
theorem energy_sigma_ratio_limit {ι : Type*} {l : Filter ι}
    {p q E : ι → ℝ} {L : ℝ} (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (hE : Tendsto (fun n=>(2*p n*q n/(p n+q n))*E n)
      l (𝓝 L)) :
    Tendsto (fun n=>E n/(1/(p n+1)+1/(q n+1)))
      l (𝓝 (L/2)) := by
  let σ := fun n=>1/(p n+1)+1/(q n+1)
  let P := fun n=>2*p n*q n/(p n+q n)
  have hσ := GreenQuotient.exponent_sigma_tendsto_zero hpt hqt
  have hPσ : Tendsto (fun n=>P n*σ n/2) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n=>1-σ n) l (𝓝 1) by
        simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hσ)
      tendsto_const_nhds
    · intro n; exact (LeastEnergy.harmonic_exponent_normalization (hp n) (hq n)).2.1
    · intro n; exact (LeastEnergy.harmonic_exponent_normalization (hp n) (hq n)).2.2
  have h := (hE.div hPσ one_ne_zero).div_const 2
  have heq (n : ι) : (P n*E n)/(P n*σ n/2)/2=E n/σ n := by
    have hP : P n ≠ 0 := (LeastEnergy.harmonic_exponent_normalization (hp n) (hq n)).1.ne'
    have hσn : σ n ≠ 0 := (GreenQuotient.exponent_sigma_bounds (hp n) (hq n)).1.ne'
    field_simp
  convert h using 1
  · funext n; exact (heq n).symm
  · congr 1; ring


/-- The local output mass vanishes below the threshold supplied by the
scaled energy. The finite far-field error disappears after normalization. -/
theorem local_mass_vanishes {r s σ A C F : ℕ→ℝ} {t c α B : ℝ}
    (ht : 0<t) (hc : 0<c) (hα : 0<α) (hαt : α<t)
    (hσ : ∀n,0<σ n) (hA : ∀n,0<A n) (hF : ∀n,0≤F n)
    (hr : Tendsto r atTop (𝓝 1)) (hs : Tendsto s atTop atTop)
    (hσt : Tendsto σ atTop (𝓝 0))
    (hAt : Tendsto (fun n=>c*σ n*A n) atTop (𝓝 t))
    {K : ℕ→ℝ} (hK : Tendsto K atTop (𝓝 1))
    (hC : ∀n,c*σ n*C n≤K n)
    (hbound : ∀ᶠ n in atTop,F n≤C n*α^(1/r n)+B) :
    Tendsto (fun n=>(F n/A n)^(s n)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n=>α^(1/r n)) atTop (𝓝 α) := by
    simpa only [one_div,inv_one,Real.rpow_one] using
      (tendsto_const_nhds (x:=α)).rpow (hr.inv₀ one_ne_zero) (Or.inl hα.ne')
  have hnum : Tendsto (fun n=>K n*α^(1/r n)+c*σ n*B) atTop (𝓝 α) := by
    simpa only [one_mul,mul_zero,zero_mul,add_zero] using
      (hK.mul hroot).add (((tendsto_const_nhds (x:=c)).mul hσt).mul_const B)
  have hR := hnum.div hAt ht.ne'
  let β := (α/t+1)/2
  have hb0 : 0<β := by dsimp [β]; positivity
  have hbt : α/t<1 := (div_lt_one ht).mpr hαt
  have hb1 : β<1 := by dsimp [β]; linarith
  have hnear := hR.eventually (gt_mem_nhds (show α/t<β by dsimp [β]; linarith))
  have hratio : ∀ᶠ n in atTop, F n/A n≤β := by
    filter_upwards [hbound,hnear] with n hn hnear
    have hscaled := mul_le_mul_of_nonneg_left hn (mul_pos hc (hσ n)).le
    have hk := mul_le_mul_of_nonneg_right (hC n) (Real.rpow_nonneg hα.le (1/r n))
    have hden : 0<c*σ n*A n := mul_pos (mul_pos hc (hσ n)) (hA n)
    have hle : c*σ n*F n ≤ K n*α^(1/r n)+c*σ n*B := by nlinarith only [hscaled,hk]
    have hdiv := div_le_div_of_nonneg_right hle hden.le
    have he : c*σ n*F n/(c*σ n*A n)=F n/A n := by
      field_simp [hc.ne', (hσ n).ne', (hA n).ne']
    rw [he] at hdiv
    exact hdiv.trans hnear.le
  have hpow : Tendsto (fun n=>β^(s n)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one β (by linarith) hb1).comp hs
  apply squeeze_zero' _ _ hpow
  · exact .of_forall (fun n=>Real.rpow_nonneg (div_nonneg (hF n) (hA n).le) _)
  · filter_upwards [hratio,hs.eventually (eventually_ge_atTop 0)] with n hn hs0
    exact Real.rpow_le_rpow (div_nonneg (hF n) (hA n).le) hn hs0

end PlanarArxiv.Concentration
