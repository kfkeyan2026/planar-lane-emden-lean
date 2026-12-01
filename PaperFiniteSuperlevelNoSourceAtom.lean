import PaperFiniteSuperlevelMeasureSupport
import PaperFiniteSuperlevelGreenMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- A uniformly bounded actual Green potential rules out every interior
atom of an unscaled weak source limit. The logarithmic singularity is essential. -/
theorem bounded_solution_source_limit_no_atom (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (Z : ∀n,Solution D (p n) (q n)) {M : ℝ} (hM : 0≤M)
    (hu : ∀n,∀x∈D.region,(Z n).u x≤M)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => domainPowerClosureFinite D (Z n).v
      (Z n).continuous_v (p n) (hp n)) atTop (𝓝 μ))
    (a : closure D.region) (ha : (a:Plane)∈D.region) :
    (μ : Measure (closure D.region)).real {a}=0 := by
  obtain ⟨r,hr,hri⟩ := Metric.isOpen_iff.mp D.isOpen (a:Plane) ha
  let δ := r/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hball : closedBall (a:Plane) (2*δ)⊆D.region := by
    intro x hx
    apply hri
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [δ]; linarith))
  have hupper (T : ℝ) (hT : 0<T) :
      (μ : Measure (closure D.region)).real {a} ≤ (2*Real.pi*M)/T := by
    have hb := finite_weak_open_real_le hweak (isOpen_ball (x:=a) (ε:=δ*Real.exp (-T)))
      (C:=(2*Real.pi*M)/T) (Eventually.of_forall fun n=>by
        have he := scaled_domain_power_real_ball D (Z n).continuous_v
          (Z n).positive_v (hp n) (show (0:ℝ)≤1 by norm_num) a (δ*Real.exp (-T))
        simp only [Real.toNNReal_one,one_smul,one_mul] at he
        rw [he,inter_eq_right.mpr (show ball (a:Plane) (δ*Real.exp (-T))⊆D.region from
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
            have hh : Real.exp (-T)≤1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith))).trans hball)]
        exact GreenOperator.solution_source_ball_mass_exp_radius D hg (hp n) (hq n) (Z n)
          hδ hT hball (hu n a ha))
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (singleton_subset_iff.mpr (mem_ball_self (by positivity))))).trans hb
  apply le_antisymm _ measureReal_nonneg
  by_contra hn
  have hm : 0<(μ : Measure (closure D.region)).real {a} := lt_of_not_ge hn
  let T := (2*Real.pi*M+1)/(μ : Measure (closure D.region)).real {a}
  have hT : 0<T := by dsimp [T]; positivity
  have hh := (le_div_iff₀ hT).mp (hupper T hT)
  have he : (μ : Measure (closure D.region)).real {a}*T=2*Real.pi*M+1 := by
    dsimp [T]
    exact mul_div_cancel₀ _ hm.ne'
  linarith

theorem bounded_solution_finite_source_limit_zero (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (Z : ∀n,Solution D (p n) (q n)) {M : ℝ} (hM : 0≤M)
    (hu : ∀n,∀x∈D.region,(Z n).u x≤M)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => domainPowerClosureFinite D (Z n).v
      (Z n).continuous_v (p n) (hp n)) atTop (𝓝 μ))
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (hsupport : (μ : Measure (closure D.region)).support ⊆ (F:Set (closure D.region))) :
    μ=0 := by
  classical
  apply FiniteMeasure.toMeasure_injective
  rw [finite_atomic_of_support_subset μ F hsupport]
  simp only [FiniteMeasure.toMeasure_zero]
  apply Finset.sum_eq_zero
  intro a ha
  rw [bounded_solution_source_limit_no_atom D hg p q hp hq Z hM hu hweak a (hF a ha)]
  simp

end PlanarArxiv.Concentration
