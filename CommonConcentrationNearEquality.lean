import LeastEnergyExponentBudget
import GreenQuotientKernelNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.CommonConcentration

theorem energy_sigma_ratio_limit {ι : Type*} {l : Filter ι}
    {p q E : ι → ℝ} (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (hE : Tendsto (fun n=>(2*p n*q n/(p n+q n))*E n)
      l (𝓝 (8*Real.pi*Real.exp 1))) :
    Tendsto (fun n=>E n/(1/(p n+1)+1/(q n+1)))
      l (𝓝 (4*Real.pi*Real.exp 1)) := by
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

/-- Near equality for the actual normalized energy follows from the energy
limit; no norm ratio or exponential limit is assumed. -/
theorem scaled_energy_power_limit {ι : Type*} {l : Filter ι}
    {σ E : ι → ℝ} {c : ℝ} (hc : 0<c)
    (hσ : ∀n,0<σ n) (hE : ∀n,0<E n)
    (hσt : Tendsto σ l (𝓝 0))
    (hEt : Tendsto (fun n=>E n/σ n) l (𝓝 c)) :
    Tendsto (fun n=>σ n*Real.log (E n)) l (𝓝 0) ∧
    Tendsto (fun n=>c*σ n*(E n)^(-(1-σ n))) l (𝓝 1) := by
  have hlog : Tendsto (fun n=>Real.log (E n/σ n)) l (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hEt
  have hsmall : Tendsto (fun n=>σ n*Real.log (σ n)) l (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_zero,mul_zero] using (Real.continuous_mul_log.tendsto 0).comp hσt
  have hprod : Tendsto (fun n=>σ n*Real.log (E n)) l (𝓝 0) := by
    have ht := (hσt.mul hlog).add hsmall
    simpa only [zero_mul,zero_add] using ht.congr (fun n=>by
      rw [Real.log_div (hE n).ne' (hσ n).ne']; ring)
  refine ⟨hprod,?_⟩
  have ht := ((tendsto_const_nhds (x:=c)).div hEt hc.ne').mul
    ((Real.continuous_exp.tendsto 0).comp hprod)
  have heq (n : ι) : c/(E n/σ n)*Real.exp (σ n*Real.log (E n)) =
      c*σ n*(E n)^(-(1-σ n)) := by
    rw [Real.rpow_def_of_pos (hE n)]
    have hid : Real.log (E n)*(-(1-σ n)) = σ n*Real.log (E n)-Real.log (E n) := by ring
    rw [hid,Real.exp_sub,Real.exp_log (hE n)]
    field_simp
  simpa only [div_self hc.ne',Real.exp_zero,mul_one] using ht.congr heq

theorem scaled_kernel_upper {D σ : ℝ} (hD : 0<D)
    (hσ : 0<σ) (hσu : σ≤(2:ℝ)/3) :
    4*Real.pi*Real.exp 1*σ*
      lpNorm (GreenQuotient.logKernel D) (ENNReal.ofReal (1/σ)) volume ≤
      Real.exp (σ*Real.log (Real.pi*D^2)+4*σ*Real.log (Real.exp 1/σ)) := by
  have hΓ : 0<Real.Gamma (1+1/σ) := Real.Gamma_pos_of_pos (by positivity)
  have hV : 0<Real.pi*D^2 := by positivity
  rw [GreenQuotient.logKernel_lpNorm hD (by positivity),one_div_one_div]
  have hid : 4*Real.pi*Real.exp 1*σ*
      ((Real.pi*D^2*Real.Gamma (1/σ+1))^σ/(4*Real.pi)) =
      Real.exp 1*σ*(Real.pi*D^2*Real.Gamma (1+1/σ))^σ := by
    rw [add_comm (1/σ) 1]; field_simp
  rw [hid]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (mul_pos (Real.exp_pos 1) hσ).ne'
      (Real.rpow_pos_of_pos (mul_pos hV hΓ) σ).ne',
    Real.log_mul (Real.exp_pos 1).ne' hσ.ne',Real.log_exp,
    Real.log_rpow (mul_pos hV hΓ),Real.log_mul hV.ne' hΓ.ne']
  nlinarith only [GreenQuotient.scaled_log_gamma_upper hσ hσu]

theorem norm_ratio_from_scaled_bounds {ι : Type*} {l : Filter ι}
    {σ A C B : ι → ℝ} {c : ℝ} (hc : 0<c)
    (hσ : ∀n,0<σ n) (hC : ∀n,0<C n)
    (hAC : ∀n,A n≤C n) (hCB : ∀n,c*σ n*C n≤B n)
    (hAt : Tendsto (fun n=>c*σ n*A n) l (𝓝 1))
    (hBt : Tendsto B l (𝓝 1)) :
    Tendsto (fun n=>c*σ n*C n) l (𝓝 1) ∧
    Tendsto (fun n=>A n/C n) l (𝓝 1) := by
  have hCt : Tendsto (fun n=>c*σ n*C n) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hAt hBt
      (fun n=>mul_le_mul_of_nonneg_left (hAC n) (mul_nonneg hc.le (hσ n).le)) hCB
  refine ⟨hCt,?_⟩
  have ht := hAt.div hCt one_ne_zero
  have heq (n : ι) : (c*σ n*A n)/(c*σ n*C n)=A n/C n := by
    have hc0 := hc.ne'; have hs0 := (hσ n).ne'; have hC0 := (hC n).ne'
    field_simp
  simpa only [div_self one_ne_zero] using ht.congr heq

theorem scaled_kernel_upper_limit {ι : Type*} {l : Filter ι}
    {σ : ι → ℝ} (D : ℝ) (hσ : ∀n,0<σ n)
    (hσt : Tendsto σ l (𝓝 0)) :
    Tendsto (fun n=>Real.exp (σ n*Real.log (Real.pi*D^2)+
      4*σ n*Real.log (Real.exp 1/σ n))) l (𝓝 1) := by
  have hlog := GreenQuotient.sigma_log_tendsto_zero (Eventually.of_forall hσ) hσt
  have ht := (hσt.mul_const (Real.log (Real.pi*D^2))).add (hlog.const_mul 4)
  have he := (Real.continuous_exp.tendsto 0).comp (show
    Tendsto (fun n=>σ n*Real.log (Real.pi*D^2)+4*σ n*Real.log (Real.exp 1/σ n)) l (𝓝 0) by
      simpa only [mul_assoc,zero_mul,mul_zero,zero_add] using ht)
  simpa only [Function.comp_def,Real.exp_zero] using he

theorem norm_tendsto_infinity_of_scaled_limit {ι : Type*} {l : Filter ι}
    {σ C : ι → ℝ} {c : ℝ} (hc : 0<c) (hσ : ∀n,0<σ n)
    (hσt : Tendsto σ l (𝓝 0))
    (ht : Tendsto (fun n=>c*σ n*C n) l (𝓝 1)) :
    Tendsto C l atTop := by
  have hs : Tendsto σ l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσt,Eventually.of_forall hσ⟩
  have hi : Tendsto (fun n=>(σ n)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp hs
  have hp := hi.atTop_mul_pos (one_div_pos.mpr hc) (ht.div_const c)
  apply hp.congr
  intro n
  have hc0 := hc.ne'; have hs0 := (hσ n).ne'
  field_simp

end PlanarPDE.CommonConcentration
