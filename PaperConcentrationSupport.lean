import PaperConcentrationDecay
import PaperConcentrationNorms
import PaperConcentrationThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.GreenQuotient
open PlanarPDE.EnergyGrowth PlanarPDE.LeastEnergy.Actual PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- A point below the sharp input-atom threshold has a zero-mass output
neighborhood. This is proved for the actual normalized PDE powers. -/
theorem subthreshold_not_in_output_support (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {L : ℝ} (hL : 0<L)
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n)) atTop (𝓝 L))
    {νv νu : ProbabilityMeasure (closure D.region)}
    (hv : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 νv))
    (hu : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 νu))
    (a : closure D.region)
    (ha : (νv : Measure (closure D.region)) {a} < ENNReal.ofReal (8*Real.pi*Real.exp 1/L)) :
    a ∉ (νu : Measure (closure D.region)).support := by
  let t := 8*Real.pi*Real.exp 1/L
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨ρ,hρ,hball⟩ := subthreshold_closed_ball νv a ht ha
  obtain ⟨α,hα,hαt,hmass⟩ := weak_closed_ball_eventually_subthreshold hv a (2*ρ) ht hball
  obtain ⟨R,hR,_hdiam,hlocal⟩ := actual_normalized_local_estimates D
  let E := fun n=>solutionEnergy (Z n)
  let r := fun n=>(p n+1)/p n
  let s := fun n=>q n+1
  let σ := fun n=>1/(p n+1)+1/(q n+1)
  let C := fun n=>lpNorm (logKernel R) (ENNReal.ofReal (1/σ n)) volume
  let A := fun n=>(E n)^(-(1-σ n))
  let c := fun n=>(E n)^(p n/(p n+1))
  let f := fun n=>D.region.indicator (fun x=>((Z n).v x)^(p n)/c n)
  let U := fun n x=>(Z n).u x/c n
  let T := D.region ∩ ball (a : Plane) ρ
  let F := fun n=>lpNorm (U n) (ENNReal.ofReal (s n)) (volume.restrict T)
  have hE (n : ℕ) : 0<E n := (actual_normalized_energy_source D (hp n) (hq n) (Z n)).1
  have hA (n : ℕ) : 0<A n := Real.rpow_pos_of_pos (hE n) _
  have hσ (n : ℕ) : 0<σ n := (exponent_sigma_bounds (hp n) (hq n)).1
  have hσt : Tendsto σ atTop (𝓝 0) := exponent_sigma_tendsto_zero hpt hqt
  have hscale := (scaled_energy_power_limit (half_pos hL) hσ hE hσt
    (energy_sigma_ratio_limit hp hq hpt hqt hEt)).2
  have hAt : Tendsto (fun n=>4*Real.pi*Real.exp 1*σ n*A n) atTop (𝓝 t) := by
    have h := hscale.const_mul (8*Real.pi*Real.exp 1/L)
    convert h using 1
    · funext n; dsimp only [A]; field_simp; ring
    · simp [t]
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.comp hpt)
    simp only [add_zero] at h
    convert h using 1
    funext n
    dsimp [r]
    field_simp [show p n≠0 by linarith [hp n]]
  have hs : Tendsto s atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 hqt
  have hUnorm (n : ℕ) : lpNorm (U n) (ENNReal.ofReal (s n))
      (volume.restrict D.region)=A n :=
    (actual_normalized_energy_source D (hp n) (hq n) (Z n)).2.2.2.2.2.2.2.1
  have hbound : ∀ᶠ n in atTop,F n≤C n*α^(1/r n)+localizationRemainder D.region R ρ := by
    filter_upwards [hmass] with n hn
    have hnorm := (actual_normalized_energy_local_probability_norms D (hp n) (hq n) (Z n)
      (show MeasurableSet (closedBall (a : Plane) (2*ρ)) from measurableSet_closedBall)).1
    have hpre : (Subtype.val ⁻¹' closedBall (a : Plane) (2*ρ) : Set (closure D.region))=
        closedBall a (2*ρ) := rfl
    rw [hpre] at hnorm
    have hnear : lpNorm (f n) (ENNReal.ofReal (r n))
        (volume.restrict (D.region ∩ closedBall (a : Plane) (2*ρ))) ≤ α^(1/r n) := by
      rw [hnorm]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg hn (by have := hp n; positivity)
    have hl := (hlocal (hp n) (hq n) (Z n)).2 (closedBall (a : Plane) (2*ρ)) T
      measurableSet_closedBall (D.isOpen.measurableSet.inter measurableSet_ball)
      inter_subset_left ρ hρ (by
        intro x hx y hy
        have hxR : dist x (a : Plane)<ρ := hx.2
        have hyR : 2*ρ<dist y (a : Plane) := lt_of_not_ge hy.2
        have hd := dist_triangle y x (a : Plane)
        rw [dist_comm y x] at hd
        rw [← dist_eq_norm]
        linarith)
    apply hl.trans
    change C n * _ + _ ≤ C n * _ + _
    gcongr
    exact lpNorm_nonneg
  have hvan := local_mass_vanishes ht (by positivity : 0<4*Real.pi*Real.exp 1)
    hα hαt hσ hA (fun _=>lpNorm_nonneg) hr hs hσt hAt
    (scaled_kernel_upper_limit R hσ hσt)
    (fun n=>scaled_kernel_upper hR (hσ n) (exponent_sigma_bounds (hp n) (hq n)).2) hbound
  have hreal : Tendsto (fun n=>(domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]) :
      Measure (closure D.region)).real (ball a ρ)) atTop (𝓝 0) := by
    apply hvan.congr
    intro n
    have hn := (actual_normalized_energy_local_probability_norms D (hp n) (hq n) (Z n)
      (show MeasurableSet (ball (a : Plane) ρ) from measurableSet_ball)).2.2
    change (F n/lpNorm (U n) (ENNReal.ofReal (s n)) (volume.restrict D.region))^(s n)=_ at hn
    rwa [hUnorm n] at hn
  have hmeasure : Tendsto (fun n=>(domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]) :
      Measure (closure D.region)) (ball a ρ)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [Function.comp_def,ENNReal.ofReal_zero,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have hz : (νu : Measure (closure D.region)) (ball a ρ)=0 := by
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu (G:=ball a ρ) isOpen_ball
    rw [hmeasure.liminf_eq] at h
    exact le_antisymm h bot_le
  exact Measure.notMem_support_iff_exists.mpr ⟨ball a ρ,ball_mem_nhds a hρ,hz⟩

end PlanarArxiv.Concentration
