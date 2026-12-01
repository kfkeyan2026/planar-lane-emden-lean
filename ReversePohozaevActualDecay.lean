import ReversePohozaevGradientUniform
import ReversePohozaevPotentialDecay
import ReversePohozaevMassThreshold

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
open SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Physical-plane decay obtained from the actual Poisson representation.
The global source bound is retained explicitly, rather than inferred from
local convergence or finite mass alone. -/
theorem actual_poisson_exponential_decay {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀x,0≤f x) (hP : ∀x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x=>Real.exp (u x)))
    {M : ℝ} (hM : 0≤M) (hbound : ∀x,f x≤M)
    {b : ℝ} (hb : b<(∫y,f y)/(2*Real.pi)) :
    ∃A:ℝ,0<A ∧ ∀x:E,Real.exp (u x)≤A/(1+‖x‖)^b := by
  obtain ⟨c,hc⟩ := actual_poisson_constant_representation hu hf hi hn hP hei
  let fc : ℂ→ℝ := fun z=>f (planeComplex.symm z)
  let uc : ℂ→ℝ := fun z=>u (planeComplex.symm z)
  have hfc : Continuous fc := hf.comp planeComplex.symm.continuous
  have hfi : Integrable fc := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have hmass : (∫z,fc z)=∫y,f y :=
    planeComplex.symm.measurePreserving.integral_comp
      planeComplex.symm.toHomeomorph.measurableEmbedding f
  have hcC : ∀z,uc z=c+renormalizedLogPotential fc z := by
    intro z
    have h := hc (planeComplex.symm z)
    rw [planarRenormalizedPotential_eq_complex] at h
    simpa only [uc,fc,LinearIsometryEquiv.apply_symm_apply] using h
  obtain ⟨A,hA,hdec⟩ := exp_decay_of_renormalizedLogPotential_representation
    hfc hfi hM (fun z=>hn _) (fun z=>hbound _) 
    (hu.continuous.comp planeComplex.symm.continuous) c hcC (by simpa only [hmass] using hb)
  refine ⟨A,hA,fun x=>?_⟩
  simpa only [uc,Function.comp_def,LinearIsometryEquiv.symm_apply_apply,planeComplex.norm_map] using hdec (planeComplex x)

/-- Both actual sources have a common exponent strictly larger than two,
once their genuine global bounds are supplied. The source masses themselves
are proved to exceed the threshold and are not hypotheses. -/
theorem actual_bounded_entire_pair_decay {u v : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x)))
    {Mu Mv : ℝ} (hbu : ∀x,Real.exp (u x)≤Mu) (hbv : ∀x,Real.exp (v x)≤Mv) :
    ∃A b:ℝ,0<A ∧ 2<b ∧ ∀x:E,
      Real.exp (u x)≤A/(1+‖x‖)^b ∧ Real.exp (v x)≤A/(1+‖x‖)^b := by
  obtain ⟨hma,hmb⟩ := actual_entire_exponential_masses_gt_two hu hv hpu hpv hiu hiv
  let a := (∫x,Real.exp (v x))/(2*Real.pi)
  let b := (∫x,Real.exp (u x))/(2*Real.pi)
  let t := (min a b+2)/2
  have ht2 : 2<t := by
    have hh : 2 < min a b := lt_min hma hmb
    dsimp [t]; linarith
  have hta : t<a := by
    have hh := min_le_left a b
    dsimp [t]; linarith
  have htb : t<b := by
    have hh := min_le_right a b
    dsimp [t]; linarith
  have hMu : 0≤Mu := le_trans (Real.exp_pos (u 0)).le (hbu 0)
  have hMv : 0≤Mv := le_trans (Real.exp_pos (v 0)).le (hbv 0)
  obtain ⟨Au,hAu,hdu⟩ := actual_poisson_exponential_decay hu
    (Real.continuous_exp.comp hv.continuous) hiv (fun x=>(Real.exp_pos _).le)
    hpu hiu hMv hbv hta
  obtain ⟨Av,hAv,hdv⟩ := actual_poisson_exponential_decay hv
    (Real.continuous_exp.comp hu.continuous) hiu (fun x=>(Real.exp_pos _).le)
    hpv hiv hMu hbu htb
  refine ⟨Au+Av,t,by linarith,ht2,fun x=>?_⟩
  constructor
  · exact (hdu x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact (hdv x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem actual_bounded_entire_pair_gradient_asymptotics {u v : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x)))
    {Mu Mv : ℝ} (hbu : ∀x,Real.exp (u x)≤Mu) (hbv : ∀x,Real.exp (v x)≤Mv) :
    Tendsto (fun x:E=> ‖x‖ • DeGiorgi.smoothGradField u x +
      ((∫y,Real.exp (v y))/(2*Real.pi)) • (‖x‖⁻¹ • x)) (cocompact E) (𝓝 0) ∧
    Tendsto (fun x:E=> ‖x‖ • DeGiorgi.smoothGradField v x +
      ((∫y,Real.exp (u y))/(2*Real.pi)) • (‖x‖⁻¹ • x)) (cocompact E) (𝓝 0) := by
  obtain ⟨A,b,hA,hb,hd⟩ := actual_bounded_entire_pair_decay hu hv hpu hpv hiu hiv hbu hbv
  exact ⟨actual_poisson_gradient_asymptotics hu (Real.continuous_exp.comp hv.continuous)
    hiv (fun x=>(Real.exp_pos _).le) hpu hiu hA.le hb (fun x=>(hd x).2),
    actual_poisson_gradient_asymptotics hv (Real.continuous_exp.comp hu.continuous)
    hiu (fun x=>(Real.exp_pos _).le) hpv hiv hA.le hb (fun x=>(hd x).1)⟩

end RadialPower.ReversePohozaev


