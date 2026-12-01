import PDEEnergyHolderPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.EnergyGrowth

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem bounded_power_source_memLp {f : X → ℝ} {L q : ℝ}
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L) (hq : 0 ≤ q) (r : ℝ≥0∞) :
    MemLp (fun x => f x ^ q) r μ := by
  apply MemLp.of_bound (hf.aemeasurable.pow_const q).aestronglyMeasurable (L^q)
  filter_upwards [hf0,hfL] with x hx0 hxL
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow hx0 hxL hq

/-- The true nonlinear source has the energy exponent prescribed by Hölder. -/
theorem integral_power_source_holder {f g : X → ℝ} {L q : ℝ}
    (hq : 0 < q) (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L) (hg0 : 0 ≤ᵐ[μ] g)
    (hg : MemLp g (ENNReal.ofReal (q+1)) μ) :
    (∫ x, g x * f x ^ q ∂μ) ≤
      (∫ x, g x ^ (q+1) ∂μ)^(1/(q+1)) *
        (∫ x, f x ^ (q+1) ∂μ)^(q/(q+1)) := by
  let t := Real.conjExponent (q+1)
  have hqt : (q+1).HolderConjugate t := Real.HolderConjugate.conjExponent (by linarith)
  have hte : t = (q+1)/q := by simpa only [add_sub_cancel_right] using hqt.conjugate_eq
  have hinv : 1/t = q/(q+1) := by rw [hte]; field_simp
  have hmul : q*t = q+1 := by rw [hte]; field_simp
  have hft := bounded_power_source_memLp hf hf0 hfL hq.le (ENNReal.ofReal t)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hqt hg0
    (hf0.mono fun x hx => Real.rpow_nonneg hx q) hg hft
  have heq : (∫ x, (f x^q)^t ∂μ) = ∫ x, f x^(q+1) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf0] with x hx
    rw [← Real.rpow_mul hx, hmul]
  rwa [heq,hinv] at hh

theorem source_mass_le_energy {f : X → ℝ} {L q : ℝ}
    (hq : 0 < q) (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L) :
    (∫ x, f x ^ q ∂μ) ≤ (μ.real Set.univ)^(1/(q+1)) *
      (∫ x, f x ^ (q+1) ∂μ)^(q/(q+1)) := by
  have hh := integral_power_source_holder (g := fun _ => 1) hq hf hf0 hfL
    (Eventually.of_forall fun _ => zero_le_one) (memLp_const 1)
  simpa only [one_mul,Real.one_rpow,integral_const,smul_eq_mul,mul_one] using hh

/-- The source mass is uniformly O(1/p) for every q ≥ p ≥ 2. -/
theorem source_mass_energy_budget {f : X → ℝ} {L p q E0 : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hE : 0 < E0)
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L)
    (henergy : (∫ x, f x ^ (q+1) ∂μ) ≤ E0/p) :
    (∫ x, f x ^ q ∂μ) ≤
      (max (μ.real Set.univ) 1 * max E0 1 * Real.exp 1)/p := by
  have hq : 0 < q := by linarith
  have hh := source_mass_le_energy hq hf hf0 hfL
  have hroot : (∫ x, f x^(q+1) ∂μ)^(q/(q+1)) ≤ (E0/p)^(q/(q+1)) :=
    Real.rpow_le_rpow (integral_nonneg_of_ae (hf0.mono fun x hx => Real.rpow_nonneg hx _))
      henergy (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left hroot (by positivity)).trans
    (fractional_energy_mass_budget hp hpq hE ENNReal.toReal_nonneg))

/-- The kernel's actual L^(p+1) budget and the energy bound already control
the first component uniformly, before any ratio-dependent argument. -/
theorem source_potential_energy_budget {f g : X → ℝ} {L p E0 C : ℝ}
    (hp : 2 ≤ p) (hE : 0 < E0) (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L)
    (henergy : (∫ x, f x ^ (p+1) ∂μ) ≤ E0/p)
    (hg0 : 0 ≤ᵐ[μ] g) (hg : MemLp g (ENNReal.ofReal (p+1)) μ)
    (hgC : (∫ x, g x^(p+1) ∂μ)^(1/(p+1)) ≤ C*(p+1)) :
    (∫ x, g x*f x^p ∂μ) ≤ C*(2*max E0 1*Real.exp 1) := by
  have hp0 : 0 < p := by linarith
  have hh := integral_power_source_holder hp0 hf hf0 hfL hg0 hg
  have hroot : (∫ x, f x^(p+1) ∂μ)^(p/(p+1)) ≤ (E0/p)^(p/(p+1)) :=
    Real.rpow_le_rpow (integral_nonneg_of_ae (hf0.mono fun x hx => Real.rpow_nonneg hx _))
      henergy (by positivity)
  calc
    _ ≤ (C*(p+1))*(E0/p)^(p/(p+1)) := hh.trans
      (mul_le_mul hgC hroot (Real.rpow_nonneg
        (integral_nonneg_of_ae (hf0.mono fun x hx => Real.rpow_nonneg hx _)) _) (by positivity))
    _ = C*((p+1)*(E0/p)^(p/(p+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (holder_peak_energy_budget hp hE) hC

end PlanarPDE.EnergyGrowth
