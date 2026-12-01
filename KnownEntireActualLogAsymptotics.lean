import KnownEntireLogAsymptotics
import ReversePohozaevFiniteMassBounded

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.KnownEntire
open RadialPower.ReversePohozaev RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem polynomial_density_tendsto_zero {f : ℂ → ℝ}
    (hn : ∀ x, 0 ≤ f x) {A b : ℝ} (hb : 0 < b)
    (hd : ∀ x, f x ≤ A/(1+‖x‖)^b) :
    Tendsto f (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℂ => 1+‖x‖) (cocompact ℂ) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have hp := ((tendsto_rpow_neg_atTop hb).comp ht).const_mul A
  simp only [Function.comp_def,mul_zero] at hp
  apply squeeze_zero hn hd
  convert hp using 1
  funext x
  rw [Real.rpow_neg (by positivity),div_eq_mul_inv]

/-- The constant term at infinity is obtained from the actual Newton formula
and the true polynomial source decay. -/
theorem actual_poisson_log_correction_tendsto {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀ x,0≤f x) (hP : ∀x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x=>Real.exp (u x)))
    {A b : ℝ} (hA : 0≤A) (hb : 2<b)
    (hd : ∀x,f x≤A/(1+‖x‖)^b) :
    ∃ c : ℝ, Tendsto (fun x : E => u x+
      ((∫ y,f y)/(2*Real.pi))*Real.log (1+‖x‖)) (cocompact E) (𝓝 c) := by
  obtain ⟨c,hc⟩ := actual_poisson_constant_representation hu hf hi hn hP hei
  let fc : ℂ→ℝ := fun z=>f (planeComplex.symm z)
  have hfc : Continuous fc := hf.comp planeComplex.symm.continuous
  have hfi : Integrable fc := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have hfn : ∀ z,0≤fc z := fun z=>hn _
  have hfd : ∀z,fc z≤A/(1+‖z‖)^b := by
    intro z
    simpa only [fc,planeComplex.symm.norm_map] using hd (planeComplex.symm z)
  have hfb : ∀z,fc z≤A := by
    intro z
    apply (hfd z).trans
    apply div_le_self hA
    exact Real.one_le_rpow (by simp) (by linarith)
  have hfl := polynomial_decay_log_moment hfc hfn hA hb hfd
  have hft := polynomial_density_tendsto_zero hfn (by linarith : 0<b) hfd
  have hh := renormalized_potential_log_correction_tendsto hfc hfi hfn hA hfb hfl hft
  have hmass : (∫z,fc z)=∫y,f y :=
    planeComplex.symm.measurePreserving.integral_comp
      planeComplex.symm.toHomeomorph.measurableEmbedding f
  have hp := (hh.const_add c).comp planeComplex.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  refine ⟨c+(∫y,fc y*Real.log (1+‖y‖))/(2*Real.pi),?_⟩
  apply hp.congr
  intro x
  change c+(renormalizedLogPotential fc (planeComplex x)+
    ((∫y,fc y)/(2*Real.pi))*Real.log (1+‖planeComplex x‖)) =
    u x+((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖)
  rw [hc x,planarRenormalizedPotential_eq_complex]
  simp only [hmass,planeComplex.norm_map,fc]
  ring

/-- Finite mass and the actual coupled equations alone give the two genuine
direction-independent constant terms at infinity. -/
theorem actual_finite_mass_entire_pair_log_asymptotics {u v : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x))) :
    ∃ cu cv : ℝ,
      Tendsto (fun x : E=>u x+((∫y,Real.exp (v y))/(2*Real.pi))*Real.log (1+‖x‖))
        (cocompact E) (𝓝 cu) ∧
      Tendsto (fun x : E=>v x+((∫y,Real.exp (u y))/(2*Real.pi))*Real.log (1+‖x‖))
        (cocompact E) (𝓝 cv) := by
  obtain ⟨A,b,hA,hb,hd⟩ := actual_finite_mass_entire_pair_decay hu hv hpu hpv hiu hiv
  obtain ⟨cu,hcu⟩ := actual_poisson_log_correction_tendsto hu
    (Real.continuous_exp.comp hv.continuous) hiv (fun x=>(Real.exp_pos _).le)
    hpu hiu hA.le hb (fun x=>(hd x).2)
  obtain ⟨cv,hcv⟩ := actual_poisson_log_correction_tendsto hv
    (Real.continuous_exp.comp hu.continuous) hiu (fun x=>(Real.exp_pos _).le)
    hpv hiv hA.le hb (fun x=>(hd x).1)
  exact ⟨cu,cv,hcu,hcv⟩

end PlanarPDE.KnownEntire
