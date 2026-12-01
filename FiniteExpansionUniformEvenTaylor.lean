import FiniteExpansionQuantitativeEvenTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem local_finite_jet_uniform_bound {F : E → H} {N : ℕ}
    (hF : ContDiffAt ℝ N F 0) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ x, ‖x‖ ≤ b →
      ContDiffAt ℝ N F x ∧ ∀ i ≤ N, ‖iteratedFDeriv ℝ i F x‖ ≤ C := by
  classical
  let C := 1+∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i F 0‖
  have hC : 0 < C := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (N+1)) =>
      norm_nonneg (iteratedFDeriv ℝ i F 0))
    dsimp [C]
    linarith
  have hji (i : ℕ) (hi : i ≤ N) :
      ∀ᶠ x in 𝓝 (0:E), ‖iteratedFDeriv ℝ i F x‖ < ‖iteratedFDeriv ℝ i F 0‖+1 :=
    ((hF.continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm).eventually
      (Iio_mem_nhds (by linarith))
  have hj : ∀ᶠ x in 𝓝 (0:E), ∀ i ∈ Finset.range (N+1),
      ‖iteratedFDeriv ℝ i F x‖ < ‖iteratedFDeriv ℝ i F 0‖+1 :=
    (Finset.eventually_all _).mpr (fun i hi => hji i (by simpa using hi))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((hF.eventually (by simp)).and hj)
  refine ⟨r/2,C,half_pos hr,hC,?_⟩
  intro x hx
  have hxr : x ∈ Metric.ball (0:E) r := by rw [Metric.mem_ball,dist_zero_right]; linarith
  obtain ⟨hc,hjets⟩ := hball hxr
  refine ⟨hc,?_⟩
  intro i hi
  have him : i ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  have hsum := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.range (N+1)) => norm_nonneg (iteratedFDeriv ℝ j F 0)) him
  have hh := hjets i him
  dsimp [C]
  linarith

theorem constant_parameter_curve_jet_bound (p : P) (t : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun u : ℝ => (u,p)) t‖ ≤ 1 := by
  have hd : deriv (fun u : ℝ => (u,p))=(fun _ => ((1:ℝ),(0:P))) := by
    funext u
    exact ((hasDerivAt_id u).prodMk (hasDerivAt_const u p)).deriv
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',hd]
  by_cases hj : j=0
  · simp [hj]
  · simp [iteratedDeriv_const,hj]

/-- A single neighborhood and a single quadratic Taylor bound work for
every nearby auxiliary parameter. This does not assume compactness. -/
theorem locally_even_sqrt_uniform_remainder {F : ℝ×P → E}
    (hF : ContDiffAt ℝ 4 F 0)
    (he : (fun z : ℝ×P => F (-z.1,z.2)) =ᶠ[𝓝 0] F) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : P, ‖p‖ ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      ‖F (Real.sqrt ρ,p)-F (0,p)-ρ • ((1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,p)) 0)‖ ≤ C*ρ^2 := by
  obtain ⟨b₀,C,hb₀,hC,hb⟩ := local_finite_jet_uniform_bound hF
  obtain ⟨r,hr,hre⟩ := Metric.mem_nhds_iff.mp he
  let b := min b₀ (r/2)
  have hbpos : 0 < b := lt_min hb₀ (half_pos hr)
  refine ⟨b,24*C,hbpos,by positivity,?_⟩
  intro p hp ρ hρ
  have hpb : ‖p‖ ≤ b₀ := hp.trans (min_le_left _ _)
  have hpr : ‖p‖ < r := (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  have hpball (t : ℝ) (ht : t ∈ Icc 0 b) : ‖(t,p)‖ ≤ b₀ := by
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2.trans (min_le_left _ _)) hpb
  have hc (t : ℝ) (ht : t ∈ Icc 0 b) : ContDiffAt ℝ 4 (fun u => F (u,p)) t :=
    (hb (t,p) (hpball t ht)).1.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hjet (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖iteratedDeriv 4 (fun u => F (u,p)) t‖ ≤ 24*C := by
    rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hh := norm_iteratedFDeriv_comp_at_le (contDiffAt_id.prodMk contDiffAt_const)
      (hb (t,p) (hpball t ht)).1 (hb (t,p) (hpball t ht)).2
      (D := (1:ℝ)) (fun i hi _ => by simpa only [one_pow,id_eq] using constant_parameter_curve_jet_bound p t hi)
    simpa only [Function.comp_def,id_eq,show (4:ℕ).factorial=24 by decide,Nat.cast_ofNat,one_pow,mul_one] using hh
  have hep : (fun t => F (-t,p)) =ᶠ[𝓝 0] (fun t => F (t,p)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    apply hre (a := (t,p))
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using ht,hpr⟩
  have hh := locally_even_sqrt_remainder_bound hbpos hc hep hjet hρ
  exact hh.trans (by nlinarith [mul_nonneg (by positivity : (0:ℝ)≤24*C) (sq_nonneg ρ)])

end RadialPower

#print axioms RadialPower.local_finite_jet_uniform_bound
#print axioms RadialPower.constant_parameter_curve_jet_bound
#print axioms RadialPower.locally_even_sqrt_uniform_remainder
