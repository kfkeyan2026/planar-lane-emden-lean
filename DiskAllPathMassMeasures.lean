import DiskAllPathMassLimits
import DiskAllPathMassUniformScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskAllPath
open CommonConcentration AllPathSourceRobin NormalizedBoundary

theorem reference_source_coefficients_bound {k : ℝ} (hk : 0 ≤ k) :
    |8*Real.pi*Real.exp (1/(1+k))| ≤ 8*Real.pi*Real.exp 1 ∧
    |8*Real.pi*Real.exp (k/(1+k))| ≤ 8*Real.pi*Real.exp 1 := by
  have hd : 0 < 1+k := by positivity
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_one hd).mpr (by linarith)))
      (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_one hd).mpr (by linarith)))
      (by positivity)

theorem actual_disk_source_mass_errors (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,(S n).v x^(p n))-
      8*Real.pi*Real.exp (1/(1+q n/p n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,(S n).u x^(q n))-
      8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) atTop (𝓝 0) := by
  have ht := actual_disk_source_mass_error p q hp hq S
  constructor
  · apply squeeze_zero_norm (fun n => ?_) ht
    rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · apply squeeze_zero_norm (fun n => ?_) ht
    rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- The normalized source probabilities are supplied from actual radial
PDE tails, independently of the new unnormalized mass conclusions. -/
theorem actual_disk_source_probabilities {p q : ℕ → ℝ}
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop) :
    Tendsto (fun n => domainPowerClosureProbability unitDisk (S n).v (S n).continuous_v
      (S n).positive_v (p n) (by linarith [hp n])) atTop (𝓝 (diracProba diskOrigin)) ∧
    Tendsto (fun n => domainPowerClosureProbability unitDisk (S n).u (S n).continuous_u
      (S n).positive_u (q n) (by linarith [hq n])) atTop (𝓝 (diracProba diskOrigin)) := by
  have hrad (n : ℕ) := DiskAllPositive.actual_disk_radial (S n)
    (by linarith [hp n]) (by linarith [hq n])
  constructor
  · apply probability_tendsto_dirac_of_real_compl_ball
    intro r hr
    simp_rw [domain_power_closure_probability_real_compl_ball]
    exact disk_normalized_power_tail_tendsto_v S (fun n => by linarith [hq n])
      (fun n => by linarith [hp n]) hpt (fun n => (hrad n).1) (fun n => (hrad n).2) hr
  · apply probability_tendsto_dirac_of_real_compl_ball
    intro r hr
    simp_rw [domain_power_closure_probability_real_compl_ball]
    exact disk_normalized_power_tail_tendsto_u S (fun n => by linarith [hp n])
      (fun n => by linarith [hq n]) hqt (fun n => (hrad n).1) (fun n => (hrad n).2) hr

theorem varying_source_test_limit (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (b : ℕ→ℝ) (hb : ∀n,0<b n)
    (P C : ℕ→ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hC : ∀ᶠn in atTop, |C n| ≤ M) (a : closure D.region)
    (hmass : Tendsto (fun n=>P n*(∫x in D.region,(w n x)^(b n))-C n) atTop (𝓝 0))
    (hweak : Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 (diracProba a))) :
    ∀ψ : Plane→ℝ,ContinuousOn ψ (closure D.region) →
      Tendsto (fun n=>P n*(∫x in D.region,ψ x*(w n x)^(b n))-C n*ψ a)
        atTop (𝓝 0) := by
  intro ψ hψ
  let f := fun n => ∫x in D.region,ψ x*((w n x)^(b n)/(∫y in D.region,(w n y)^(b n)))
  have ht : Tendsto f atTop (𝓝 (ψ a)) :=
    domain_power_probability_dirac_tests D w hw hpos b hb a hweak ψ hψ
  have hu := uniform_smul_varying (X:=Unit) (K:=univ)
    (f:=fun n _=>f n) (g:=fun _=>ψ a) (norm_nonneg (ψ a)) hM
    (fun _ _=>le_rfl) (fun ε hε=>by
      filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with n hn
      intro x hx
      simpa only [dist_eq_norm] using hn) hC hmass
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu ε hε] with n hn
  have hh := hn () (mem_univ ())
  have hm : (∫x in D.region,(w n x)^(b n))≠0 :=
    (domain_positive_power_integral_pos D (hw n) (hpos n) (hb n)).ne'
  have he : f n=(∫x in D.region,ψ x*(w n x)^(b n))/(∫x in D.region,(w n x)^(b n)) := by
    dsimp only [f]
    simp_rw [←mul_div_assoc]
    exact integral_div _ _
  rw [he] at hh
  simp only [smul_eq_mul] at hh
  have hcancel : (P n*(∫x in D.region,(w n x)^(b n)))*
      ((∫x in D.region,ψ x*(w n x)^(b n))/(∫x in D.region,(w n x)^(b n)))=
      P n*(∫x in D.region,ψ x*(w n x)^(b n)) := by field_simp
  rw [hcancel] at hh
  simpa only [dist_eq_norm,sub_zero] using hh

theorem actual_disk_source_tests_above_two {p q : ℕ → ℝ}
    (S : ∀n,Solution unitDisk (p n) (q n)) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop) :
    ∀ψ : Plane→ℝ,ContinuousOn ψ (closure unitDisk.region) →
    Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).v x^(p n))-
      (8*Real.pi*Real.exp (1/(1+q n/p n)))*ψ 0) atTop (𝓝 0) ∧
    Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).u x^(q n))-
      (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n)))*ψ 0) atTop (𝓝 0) := by
  have hm := actual_disk_source_mass_errors p q hpt hqt S
  have hw := actual_disk_source_probabilities S hp hq hpt hqt
  have hc n := reference_source_coefficients_bound (div_nonneg (by linarith [hq n]) (by linarith [hp n]))
  have hv := varying_source_test_limit unitDisk (fun n=>(S n).v)
    (fun n=>(S n).continuous_v) (fun n=>(S n).positive_v) p (fun n=>by linarith [hp n])
    (fun n=>2*p n*q n/(p n+q n)) (fun n=>8*Real.pi*Real.exp (1/(1+q n/p n)))
    (by positivity) (Eventually.of_forall (fun n=>(hc n).1)) diskOrigin hm.1 hw.1
  have hu := varying_source_test_limit unitDisk (fun n=>(S n).u)
    (fun n=>(S n).continuous_u) (fun n=>(S n).positive_u) q (fun n=>by linarith [hq n])
    (fun n=>2*p n*q n/(p n+q n)) (fun n=>8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n)))
    (by positivity) (Eventually.of_forall (fun n=>(hc n).2)) diskOrigin hm.2 hw.2
  exact fun ψ hψ=>⟨hv ψ hψ,hu ψ hψ⟩

/-- Varying-coefficient weak source limits on the whole original path. -/
theorem actual_disk_source_tests (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n)) :
    ∀ψ : Plane→ℝ,ContinuousOn ψ (closure unitDisk.region) →
    Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).v x^(p n))-
      (8*Real.pi*Real.exp (1/(1+q n/p n)))*ψ 0) atTop (𝓝 0) ∧
    Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).u x^(q n))-
      (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n)))*ψ 0) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ=>n+N) := fun _ _ h=>Nat.add_lt_add_right h N
  have ht := actual_disk_source_tests_above_two (fun n=>S (n+N))
    (fun n=>(hN _ (Nat.le_add_left N n)).1) (fun n=>(hN _ (Nat.le_add_left N n)).2)
    (hp.comp hs.tendsto_atTop) (hq.comp hs.tendsto_atTop)
  exact fun ψ hψ=>⟨(tendsto_add_atTop_iff_nat N).mp (ht ψ hψ).1,
    (tendsto_add_atTop_iff_nat N).mp (ht ψ hψ).2⟩

end PlanarPDE.DiskAllPath
