import AllPathSourceRobinCutoffDecomposition

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Source mass one and a genuinely vanishing cutoff remainder force the
cutoff to equal one at the actual weak-limit atom. Its location outside the
chosen strip need not be postulated. -/
theorem cutoff_eq_one_at_dirac_of_residual {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (χ : E→ℝ) (hχ : Continuous χ) (f : ℕ→E→ℝ)
    (hf : ∀n,IntegrableOn (f n) Ω) (hmass : ∀n,(∫y in Ω,f n y)=1)
    (a : E) (hweak : Tendsto (fun n=>∫y in Ω,χ y*f n y) atTop (𝓝 (χ a)))
    (M : ℕ→ℝ) (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ᶠn in atTop,∀ᵐy∂volume.restrict Ω,|(1-χ y)*f n y|≤M n) : χ a=1 := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hχi (n : ℕ) : IntegrableOn (fun y=>χ y*f n y) Ω :=
    original_continuous_weight_integrable hΩ hb hχ.continuousOn (hf n)
  have he (n : ℕ) : (∫y in Ω,(1-χ y)*f n y)=1-(∫y in Ω,χ y*f n y) := by
    simp only [sub_mul,one_mul]
    rw [integral_sub (hf n) (hχi n),hmass n]
  have hzero : Tendsto (fun n=>∫y in Ω,(1-χ y)*f n y) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM.mul_const ((volume.restrict Ω).real univ))
    filter_upwards [hbound] with n hn
    have hmajor : Integrable (fun _ : E=>M n) (volume.restrict Ω) := integrable_const _
    have hi := norm_integral_le_of_norm_le (f:=fun y=>(1-χ y)*f n y) hmajor
      (by simpa only [Real.norm_eq_abs] using hn)
    simpa only [integral_const,smul_eq_mul,mul_comm,measureReal_def,Measure.restrict_apply_univ] using hi
  have hother : Tendsto (fun n=>∫y in Ω,(1-χ y)*f n y) atTop (𝓝 (1-χ a)) := by
    simpa only [he] using tendsto_const_nhds.sub hweak
  have hh := tendsto_nhds_unique hother hzero
  linarith

end PlanarPDE.AllPathSourceRobin
