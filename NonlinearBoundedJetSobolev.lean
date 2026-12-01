import NonlinearSpatialIncrementSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_continuous_memLp_lpNorm_general {Y:Type*} [NormedAddCommGroup Y]
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E→Y}
    (hf:ContinuousOn f Ω) {A:ℝ} (hA:0≤A) (hbound:∀x∈Ω,‖f x‖≤A) :
    MemLp f 2 (volume.restrict Ω) ∧ lpNorm f 2 (volume.restrict Ω)≤A*(volume Ω).toReal^(1/2:ℝ) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hm : AEStronglyMeasurable f (volume.restrict Ω) := hf.aestronglyMeasurable hΩ.measurableSet
  have hp : ∀ᵐx ∂volume.restrict Ω,‖f x‖≤A :=
    (ae_restrict_mem hΩ.measurableSet).mono (fun x hx=>hbound x hx)
  refine ⟨MemLp.of_bound hm A hp,?_⟩
  have hl := lpNorm_le_of_ae_norm_le hm (memLp_const (μ:=volume.restrict Ω) A)
    (hp.mono fun x hx=>by simpa only [Real.norm_eq_abs,abs_of_nonneg hA] using hx)
  refine hl.trans_eq ?_
  rw [lpNorm_const' (by norm_num) (by norm_num)]
  simp only [Real.norm_eq_abs,abs_of_nonneg hA,ENNReal.toReal_ofNat,Measure.real,
    Measure.restrict_apply_univ,one_div]

/-- Uniform bounds on the actual first two jets construct genuine W22
witnesses and their quantitative norm on a bounded open domain. -/
theorem bounded_two_jets_w22 {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {f:E→ℝ} (hf:ContDiffOn ℝ 2 f Ω) {A:ℝ} (hA:0≤A)
    (hjets:∀x∈Ω,∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n f x‖≤A) :
    ∃w:DeGiorgi.MemW1pWitness 2 f Ω,
      ∃wd:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x i) Ω,
        w22Size w wd≤9*A*(volume Ω).toReal^(1/2:ℝ) := by
  have hcD : ContinuousOn (fderiv ℝ f) Ω := by
    intro x hx
    exact (((hf x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hcH : ContinuousOn (fun x=>iteratedFDeriv ℝ 2 f x) Ω := by
    intro x hx
    exact (((hf x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨h0,h0N⟩ := bounded_continuous_memLp_lpNorm hΩ hb hf.continuousOn hA
    (fun x hx=>by simpa only [norm_iteratedFDeriv_zero] using hjets x hx 0 (by omega))
  obtain ⟨h1,h1N⟩ := bounded_continuous_memLp_lpNorm hΩ hb hcD hA
    (fun x hx=>by simpa only [norm_iteratedFDeriv_one] using hjets x hx 1 (by omega))
  obtain ⟨h2,h2N⟩ := bounded_continuous_memLp_lpNorm_general hΩ hb hcH hA
    (fun x hx=>hjets x hx 2 (by omega))
  refine ⟨classicalL2Witness hΩ (hf.of_le (by norm_num)) h0 h1,
    classicalSecondL2Witness hΩ hf h1 h2,?_⟩
  have hh := classicalSecondL2Witness_size_le hΩ hf h0 h1 h2
  nlinarith only [hh,h0N,h1N,h2N]

end RadialPower.Residual.Spatial

