import NonlinearSpatialClassicalNorm
import NonlinearSpatialHessianL2
import NonlinearSpatialFirstIncrement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_continuous_memLp_lpNorm {Y : Type*} [NormedAddCommGroup Y]
    [SecondCountableTopology Y] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : E → Y} (hf : ContinuousOn f Ω)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀x∈Ω,‖f x‖ ≤ C) :
    MemLp f 2 (volume.restrict Ω) ∧
      lpNorm f 2 (volume.restrict Ω) ≤ C*(volume Ω).toReal^(1/2 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hm : AEStronglyMeasurable f (volume.restrict Ω) :=
    hf.aestronglyMeasurable hΩ.measurableSet
  have hpoint : ∀ᵐx ∂volume.restrict Ω,‖f x‖ ≤ C :=
    (ae_restrict_mem hΩ.measurableSet).mono (fun x hx => hbound x hx)
  refine ⟨MemLp.of_bound hm C hpoint,?_⟩
  have hle := lpNorm_le_of_ae_norm_le hm (memLp_const (μ := volume.restrict Ω) C)
    (hpoint.mono fun x hx => by simpa only [Real.norm_eq_abs,abs_of_nonneg hC] using hx)
  refine hle.trans_eq ?_
  rw [lpNorm_const' (by norm_num) (by norm_num)]
  simp only [Real.norm_eq_abs,abs_of_nonneg hC,ENNReal.toReal_ofNat,Measure.real,
    Measure.restrict_apply_univ,one_div]

/-- A genuine nonlinear forcing W22 estimate. The only second-order L2 input
is the correction's actual Hessian. Target weak derivatives and their size
are constructed, using actual chain rules and two integrations by parts. -/
theorem nonlinear_increment_w22_bound
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F : ℝ → ℝ} {u w : E → ℝ} (hF : ContDiff ℝ 3 F)
    (hu : ContDiffOn ℝ 2 u Ω) (hw : ContDiffOn ℝ 2 w Ω)
    {K M a : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hbase : ∀x∈Ω,‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M)
    (hsmall : ∀x∈Ω,|w x| ≤ a ∧ ‖fderiv ℝ w x‖ ≤ a)
    (hscalar : ∀x∈Ω,∀t : ℝ,|t| ≤ 1 →
      |deriv F (u x+t)| ≤ K ∧ |deriv (deriv F) (u x+t)| ≤ K ∧
        |deriv (deriv (deriv F)) (u x+t)| ≤ K)
    (hH : MemLp (fun x => iteratedFDeriv ℝ 2 w x) 2 (volume.restrict Ω)) :
    ∃v : DeGiorgi.MemW1pWitness 2 (fun y => F (u y+w y)-F (u y)) Ω,
      ∃vd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => v.weakGrad x i) Ω,
        w22Size v vd ≤ K*(4*lpNorm (fun x => iteratedFDeriv ℝ 2 w x)
          2 (volume.restrict Ω)+a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ)) := by
  let N := fun y => F (u y+w y)-F (u y)
  have hN : ContDiffOn ℝ 2 N Ω :=
    ((hF.of_le (by norm_num)).comp_contDiffOn (hu.add hw)).sub
      ((hF.of_le (by norm_num)).comp_contDiffOn hu)
  have hv (x : E) (hx : x∈Ω) : ‖N x‖ ≤ K*a := by
    have hdiff := bounded_shift_difference zero_le_one (hF.differentiable (by norm_num))
      (fun t ht => (hscalar x hx t ht).1) ((hsmall x hx).1.trans ha1)
    exact hdiff.trans (mul_le_mul_of_nonneg_left (hsmall x hx).1 hK)
  have hd (x : E) (hx : x∈Ω) : ‖fderiv ℝ N x‖ ≤ K*a*(1+M) := by
    have hdiff := scalar_composition_first_increment_norm x (hF.of_le (by norm_num))
      (((hu x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
      (((hw x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
      zero_le_one (hscalar x hx (w x) ((hsmall x hx).1.trans ha1)).1
      (fun t ht => (hscalar x hx t ht).2.1) ((hsmall x hx).1.trans ha1)
    refine hdiff.trans ?_
    calc
      _ ≤ K*a+K*a*M := by gcongr <;> first | exact (hsmall x hx).1 | exact (hsmall x hx).2 | exact (hbase x hx).1
      _ = _ := by ring
  obtain ⟨h0,h0b⟩ := bounded_continuous_memLp_lpNorm hΩ hb hN.continuousOn (by positivity) hv
  have hDc : ContinuousOn (fderiv ℝ N) Ω := by
    intro x hx
    exact (((hN x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨h1,h1b⟩ := bounded_continuous_memLp_lpNorm hΩ hb hDc (by positivity) hd
  obtain ⟨h2,h2b⟩ := nonlinear_increment_hessian_L2 hΩ hb hF hu hw hK hM ha ha1 hbase hsmall
    (fun x hx => ⟨(hscalar x hx (w x) ((hsmall x hx).1.trans ha1)).1,
      fun t ht => (hscalar x hx t ht).2.1,fun t ht => (hscalar x hx t ht).2.2⟩) hH
  refine ⟨classicalL2Witness hΩ (hN.of_le (by norm_num)) h0 h1,
    classicalSecondL2Witness hΩ hN h1 h2,?_⟩
  have hh := classicalSecondL2Witness_size_le hΩ hN h0 h1 h2
  refine hh.trans ?_
  calc
    _ ≤ (K*a)*(volume Ω).toReal^(1/2 : ℝ)+
        4*(K*a*(1+M)*(volume Ω).toReal^(1/2 : ℝ))+
        4*(K*(lpNorm (fun x => iteratedFDeriv ℝ 2 w x) 2 (volume.restrict Ω)+
          a*(M^2+3*M+1)*(volume Ω).toReal^(1/2 : ℝ))) := by
      gcongr
    _ = _ := by ring

end RadialPower.Residual.Spatial
