import PaperSourceExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration

theorem compact_bound_of_local_bounds (D : Domain) (p q : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {S : Set PlanarPDE.Plane} (hS : IsCompact S)
    (hlocal : ∀ a ∈ S, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in atTop, ∀ x ∈ D.region∩ball a r,
        (Z n).u x+(Z n).v x ≤ K/min (p n) (q n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ x ∈ D.region∩S,
      (Z n).u x+(Z n).v x ≤ K/min (p n) (q n) := by
  classical
  choose r hr K hK hb using fun a : S => hlocal a a.property
  obtain ⟨F,hcover⟩ := hS.elim_finite_subcover (fun a : S => ball (a : PlanarPDE.Plane) (r a))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
  let C := 1+∑ a ∈ F, K a
  have hsum : 0 ≤ ∑ a ∈ F, K a := Finset.sum_nonneg (fun a _ => (hK a).le)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  have hev : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ x ∈ D.region∩ball (a : PlanarPDE.Plane) (r a),
      (Z n).u x+(Z n).v x ≤ K a/min (p n) (q n) :=
    (eventually_all_finite F.finite_toSet).mpr (fun a _ => hb a)
  filter_upwards [hev,hpt.eventually_gt_atTop 0,hqt.eventually_gt_atTop 0] with n hn hp hq x hx
  obtain ⟨a,ha,hxa⟩ := (by simpa only [mem_iUnion,exists_prop] using hcover hx.2 :
    ∃ a ∈ F, x ∈ ball (a : PlanarPDE.Plane) (r a))
  have hKsum := Finset.single_le_sum (fun a _ => (hK a).le) ha
  exact (hn a ha x ⟨hx.1,hxa⟩).trans
    (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (lt_min hp hq).le)

/-- Uniform smallness of the actual scaled sources on every compact set
disjoint from the atoms of both energy limits, including boundary points. -/
theorem compact_sources_vanish (D : Domain) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    {μ ν : FiniteMeasure (closure D.region)}
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 ν))
    {S : Set PlanarPDE.Plane} (hS : IsCompact S) (hSD : S ⊆ closure D.region)
    (hSμ : ∀ a ∈ S, ∀ ha : a ∈ closure D.region,
      (μ : Measure (closure D.region)) {⟨a,ha⟩}=0 ∧ (ν : Measure (closure D.region)) {⟨a,ha⟩}=0) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region∩S,
      P (p n) (q n)*((Z n).v x)^(p n) < ε ∧
      P (p n) (q n)*((Z n).u x)^(q n) < ε := by
  obtain ⟨K,hK,hlocal⟩ := compact_bound_of_local_bounds D p q hpt hqt Z hS (by
    intro a ha
    exact local_smallness_of_energy_nonatoms D p q hp hq hpt hqt Z hB hμ hν
      ⟨a,hSD ha⟩ (hSμ a ha _).1 (hSμ a ha _).2)
  have hscaled := local_scaled_sources_bound D p q hpt hqt Z S hK hlocal
  have hmt : Tendsto (fun n => min (p n) (q n)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    filter_upwards [hpt.eventually_ge_atTop c,hqt.eventually_ge_atTop c] with n hn hm
    exact le_min hn hm
  intro ε hε
  have he := (hmt.const_div_atTop (2*K^2)).eventually (gt_mem_nhds hε)
  filter_upwards [hscaled,he] with n hn hs x hx
  exact ⟨(hn x hx).1.trans_lt hs,(hn x hx).2.trans_lt hs⟩

end PlanarArxiv.Concentration
