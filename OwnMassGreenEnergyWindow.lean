import AllPathSourceRobinActualConclusions

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.OwnMassGreen
open CommonConcentration LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem harmonic_exponent_between {p q : ℝ} (hp : 0<p) (hpq : p≤q) :
    p≤2*p*q/(p+q) ∧ 2*p*q/(p+q)≤2*p := by
  have hq : 0<q := hp.trans_le hpq
  constructor
  · apply (le_div_iff₀ (by positivity : 0<p+q)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0<p+q)).mpr
    nlinarith [sq_nonneg p]

/-- The actual harmonic-exponent normalization gives a two-sided energy
window at the smaller exponent. No bounded ratio is used. -/
theorem ordered_energy_window {p q E : ℕ→ℝ} {L : ℝ}
    (hL : 0<L) (hE : ∀ᶠn in atTop,0<E n)
    (horder : ∀ᶠn in atTop,0<p n ∧ p n≤q n)
    (hlimit : Tendsto (fun n=>(2*p n*q n/(p n+q n))*E n) atTop (𝓝 L)) :
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠn in atTop,c/p n≤E n ∧ E n≤C/p n := by
  refine ⟨L/4,2*L,by positivity,by positivity,?_⟩
  have hlo := hlimit.eventually (lt_mem_nhds (show L/2<L by linarith))
  have hup := hlimit.eventually (gt_mem_nhds (show L<2*L by linarith))
  filter_upwards [hE,horder,hlo,hup] with n hEn hn hln hun
  obtain ⟨hPlo,hPup⟩ := harmonic_exponent_between hn.1 hn.2
  have hloE := mul_le_mul_of_nonneg_right hPlo hEn.le
  have hupE := mul_le_mul_of_nonneg_right hPup hEn.le
  constructor
  · apply (div_le_iff₀ hn.1).mpr
    nlinarith
  · apply (le_div_iff₀ hn.1).mpr
    nlinarith

theorem actual_ordered_energy_window (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (horder : ∀ᶠn in atTop,p n≤q n)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) :
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠn in atTop,
      c/p n ≤ solutionEnergy (Z n) ∧ solutionEnergy (Z n) ≤ C/p n := by
  apply ordered_energy_window (by positivity)
    (Eventually.of_forall fun n=>(actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1)
    _ hEt
  exact horder.mono (fun n hn=>⟨by linarith [hp n],hn⟩)

end PlanarPDE.OwnMassGreen
