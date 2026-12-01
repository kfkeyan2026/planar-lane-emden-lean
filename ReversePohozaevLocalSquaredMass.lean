import ReversePohozaevLocalExponential
import ReversePohozaevLocalSourceTail
import LinearLocalRescaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_local_squared_exponential_mass :
    ∃C:ℝ,0<C ∧ ∀(u f:E→ℝ),ContDiff ℝ 2 u → Continuous f →
      (∀x,0≤f x) → (∀x,-Laplacian.laplacian u x=f x) →
      Integrable (fun x=>Real.exp (u x)) →
      (∫x in ball (0:E) 4,f x)≤Real.pi →
      (∫x in ball (0:E) 2,Real.exp (2*u x))≤C*(∫x,Real.exp (u x))^2 := by
  obtain ⟨K,hK,hpot⟩ := positive_local_potential_exp_integral
  refine ⟨K/Real.pi^2,by positivity,?_⟩
  intro u f hu hf hn hP hi hm
  obtain ⟨W,hW,he,hWn,hh⟩ := actual_positive_local_newton_decomposition hu hf hn hP (by norm_num : (1:ℝ)≤4)
  have hKI := hpot f W hf hn hm hW.continuous he
  let M := ∫x,Real.exp (u x)
  have hM : 0≤M := integral_nonneg fun x=>(Real.exp_pos _).le
  have hpoint (x:E) (hx:x∈ball (0:E) 2) :
      Real.exp (2*u x)≤(M/Real.pi)^2*Real.exp (2*W x) := by
    have hx' : ‖x‖<2 := by simpa only [mem_ball,dist_zero_right] using hx
    have hb := local_harmonic_part_exp_bound hu.continuous hW.continuous hi hWn hh
      hx'.le
    have hb' : Real.exp (u x-W x)≤M/Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by simpa only [M,mul_comm] using hb)
    have hsq := pow_le_pow_left₀ (Real.exp_pos (u x-W x)).le hb' 2
    calc
      Real.exp (2*u x)=(Real.exp (u x-W x))^2*Real.exp (2*W x) := by
        rw [←Real.exp_nat_mul,←Real.exp_add]
        congr 1
        push_cast
        ring
      _≤(M/Real.pi)^2*Real.exp (2*W x) := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  have hiu : IntegrableOn (fun x=>Real.exp (2*u x)) (ball (0:E) 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 2)).mono_set ball_subset_closedBall
  have hiW : IntegrableOn (fun x=>Real.exp (2*W x)) (ball (0:E) 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul hW.continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 2)).mono_set ball_subset_closedBall
  calc
    _≤∫x in ball (0:E) 2,(M/Real.pi)^2*Real.exp (2*W x) :=
      setIntegral_mono_on hiu (hiW.const_mul _) measurableSet_ball hpoint
    _=(M/Real.pi)^2*(∫x in ball (0:E) 2,Real.exp (2*W x)) := integral_const_mul _ _
    _≤(M/Real.pi)^2*K := mul_le_mul_of_nonneg_left hKI (sq_nonneg _)
    _=(K/Real.pi^2)*M^2 := by ring

theorem actual_poisson_uniform_local_squared_mass {u f:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hf:Continuous f) (hn:∀x,0≤f x)
    (hP:∀x,-Laplacian.laplacian u x=f x)
    (hi:Integrable (fun x=>Real.exp (u x))) (hfi:Integrable f) :
    ∃L B:ℝ,0<L ∧ 0<B ∧ ∀c:E,L≤‖c‖ →
      (∫y in ball (0:E) 2,Real.exp (2*u (c+y)))≤B := by
  obtain ⟨L,hL,hsmall⟩ := local_source_mass_small_at_infinity hf hfi hn 4 Real.pi_pos
  obtain ⟨C,hC,hlocal⟩ := actual_local_squared_exponential_mass
  let B := C*(∫x,Real.exp (u x))^2+1
  refine ⟨L,B,hL,by dsimp [B]; positivity,?_⟩
  intro c hc
  have huc : ContDiff ℝ 2 (fun y=>u (c+y)) := hu.comp (contDiff_const.add contDiff_id)
  have hfc : Continuous (fun y=>f (c+y)) := hf.comp (continuous_const.add continuous_id)
  have hpc (y:E) : -Laplacian.laplacian (fun z=>u (c+z)) y=f (c+y) := by
    have he := ProjectedLinear.laplacian_translate_rescale u c (δ:=1) one_ne_zero y
    simp only [one_smul,one_pow,one_mul] at he
    rw [he]
    exact hP _
  have hb := hlocal (fun y=>u (c+y)) (fun y=>f (c+y)) huc hfc (fun y=>hn _) hpc
    (integrable_translate hi c) (hsmall c hc)
  rw [whole_integral_translate (fun x:E=>Real.exp (u x)) c] at hb
  exact hb.trans (by dsimp [B]; linarith)

end RadialPower.ReversePohozaev
