import RobinMinimumConcentrationPath

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace PlanarPDE.RobinMinimum
open NormalizedBoundary CommonConcentration AllPathSourceRobin

theorem normalize_positive_probability_multiple {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : ProbabilityMeasure X) {c : ℝ≥0} (hc : c≠0) :
    (c • μ.toFiniteMeasure).normalize=μ := by
  have hm : (c • μ.toFiniteMeasure).mass=c := by
    change (c • μ.toFiniteMeasure) univ=c
    rw [FiniteMeasure.smul_apply]
    change c*μ.toFiniteMeasure.mass=c
    rw [ProbabilityMeasure.mass_toFiniteMeasure,mul_one]
  have hn : c • μ.toFiniteMeasure≠0 :=
    (FiniteMeasure.mass_nonzero_iff _).mp (by rw [hm];exact hc)
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s _hs
  rw [FiniteMeasure.normalize_eq_of_nonzero _ hn,hm,FiniteMeasure.smul_apply,smul_eq_mul]
  simp only [ProbabilityMeasure.coeFn_toFiniteMeasure,inv_mul_cancel_left₀ hc]

/-- The original scaled finite-measure convergence implies convergence of
the actual normalized source probability; positivity supplies every normalization. -/
theorem probability_tendsto_of_scaled_finite_tendsto (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (b P : ℕ→ℝ)
    (hb : ∀n,0<b n) (hP : ∀n,0<P n) {L : ℝ} (hL : 0<L)
    (a : closure D.region)
    (hweak : Tendsto (fun n=>Real.toNNReal (P n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n))
      atTop (𝓝 (Real.toNNReal L • (diracProba a).toFiniteMeasure))) :
    Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 (diracProba a)) := by
  let : Nonempty (closure D.region) := ⟨a⟩
  have hLn : Real.toNNReal L≠0 := ne_of_gt (Real.toNNReal_pos.mpr hL)
  have hlimn : Real.toNNReal L • (diracProba a).toFiniteMeasure≠0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    change (Real.toNNReal L • (diracProba a).toFiniteMeasure) univ≠0
    rw [FiniteMeasure.smul_apply]
    change Real.toNNReal L*(diracProba a).toFiniteMeasure.mass≠0
    rwa [ProbabilityMeasure.mass_toFiniteMeasure,mul_one]
  have ht := FiniteMeasure.tendsto_normalize_of_tendsto hweak hlimn
  have he n : (Real.toNNReal (P n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n)).normalize =
      domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n) := by
    rw [domainPowerClosureFinite_eq_mass_smul D (hw n) (hpos n) (hb n),smul_smul]
    apply normalize_positive_probability_multiple
    exact mul_ne_zero (ne_of_gt (Real.toNNReal_pos.mpr (hP n)))
      (ne_of_gt (Real.toNNReal_pos.mpr (domain_positive_power_integral_pos D (hw n) (hpos n) (hb n))))
  simpa only [he,normalize_positive_probability_multiple (diracProba a) hLn] using ht

theorem energy_germ_of_scaled_finite_limits (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region)
    (hV : Tendsto (fun n=>Real.toNNReal (2*p n*q n/(p n+q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (Real.toNNReal (8*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure)))
    (hU : Tendsto (fun n=>Real.toNNReal (2*p n*q n/(p n+q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (Real.toNNReal (8*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure))) :
    EnergyConcentrationGerm D p q Z a := by
  have hP (n : ℕ) : 0<2*p n*q n/(p n+q n) := div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n))
    (add_pos (hp n) (hq n))
  have hL : 0<8*Real.pi*Real.exp 1 := by positivity
  have htV := probability_tendsto_of_scaled_finite_tendsto D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v) (fun n=>p n+1)
    (fun n=>2*p n*q n/(p n+q n)) (fun n=>by linarith [hp n]) hP hL a hV
  have htU := probability_tendsto_of_scaled_finite_tendsto D (fun n=>(Z n).u)
    (fun n=>(Z n).continuous_u) (fun n=>(Z n).positive_u) (fun n=>q n+1)
    (fun n=>2*p n*q n/(p n+q n)) (fun n=>by linarith [hq n]) hP hL a hU
  refine ⟨0,(fun n=>by simpa using (show 0<p n+1 by linarith [hp n])),
    (fun n=>by simpa using (show 0<q n+1 by linarith [hq n])),?_,?_⟩
  · simpa only [Nat.add_zero] using htV
  · simpa only [Nat.add_zero] using htU

end PlanarPDE.RobinMinimum
