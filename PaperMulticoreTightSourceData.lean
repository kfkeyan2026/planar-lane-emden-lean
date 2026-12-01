import PaperMulticoreTruncatedSources

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

theorem TightPeakLimit.truncated_source_eq {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) (n : ℕ) :
    T.localSequence.sourceU n=peakSourceU Z ξ (R/2) (T.j n) ∧
    T.localSequence.sourceV n=peakSourceV Z ξ (R/2) (T.j n) := by
  let s := T.localSequence
  have hU : s.sourceU n=(ball (0:Plane) (s.radius n)).indicator
      (fun x=>RadialPower.powerSource (s.p n) (s.V n x)) := by
    funext x
    by_cases hx : x∈ball (0:Plane) (s.radius n)
    · simp only [PositiveLocalSequence.sourceU,indicator_of_mem hx,PositiveLocalSequence.f,
        RadialPower.powerSource,max_eq_left (s.actual_normalized_pde n x (ball_subset_closedBall hx)).2.1.le]
    · simp only [PositiveLocalSequence.sourceU,indicator_of_notMem hx]
  have hV : s.sourceV n=(ball (0:Plane) (s.radius n)).indicator
      (fun x=>RadialPower.powerSource (s.q n) (s.U n x)) := by
    funext x
    by_cases hx : x∈ball (0:Plane) (s.radius n)
    · simp only [PositiveLocalSequence.sourceV,indicator_of_mem hx,PositiveLocalSequence.g,
        RadialPower.powerSource,max_eq_left (s.actual_normalized_pde n x (ball_subset_closedBall hx)).1.le]
    · simp only [PositiveLocalSequence.sourceV,indicator_of_notMem hx]
  constructor
  · simpa only [s,PositiveLocalSequence.radius,T.radius_eq,T.scale_eq,T.normalizedV_eq,T.p_eq,
      Function.comp_apply,peakSourceU] using hU
  · simpa only [s,PositiveLocalSequence.radius,T.radius_eq,T.scale_eq,T.normalizedU_eq,T.q_eq,
      Function.comp_apply,peakSourceV] using hV

theorem TightPeakLimit.total_source_limits {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) :
    Tendsto (fun n=>∫x,T.localSequence.sourceU n x) atTop (𝓝 (2*Real.pi*(2*(1+T.κ)))) ∧
    Tendsto (fun n=>∫x,T.localSequence.sourceV n x) atTop (𝓝 (2*Real.pi*(2*(1+T.κ⁻¹)))) := by
  let s := T.localSequence
  have hu : ∀K:ℝ,TendstoUniformlyOn s.U T.U atTop (closedBall 0 K) := by
    rw [show s.U=fun n=>peakNormalizedU Z ξ (T.j n) from T.normalizedU_eq]
    exact fun K=>(T.firstJets K).1
  have hv : ∀K:ℝ,TendstoUniformlyOn s.V T.V atTop (closedBall 0 K) := by
    rw [show s.V=fun n=>peakNormalizedV Z ξ (T.j n) from T.normalizedV_eq]
    exact fun K=>(T.firstJets K).2.1
  have hm := s.actual_mass_limits_of_tightness T.smoothU.continuous T.smoothV.continuous hu hv T.tightness
  have hmU : Tendsto s.massU atTop (𝓝 (2*(1+T.κ))) := by
    simpa only [show (∫x,Real.exp (T.V x))/(2*Real.pi)=2*(1+T.κ) from T.necessary.mass_u] using hm.2.2.1
  have hmV : Tendsto s.massV atTop (𝓝 (2*(1+T.κ⁻¹))) := by
    simpa only [show (∫x,Real.exp (T.U x))/(2*Real.pi)=2*(1+T.κ⁻¹) from T.necessary.mass_v] using hm.2.2.2
  have heU n : (2*Real.pi)*s.massU n=∫x,s.sourceU n x := by
    rw [(s.source_total_integrals n).1]
    dsimp [PositiveLocalSequence.massU]
    field_simp
  have heV n : (2*Real.pi)*s.massV n=∫x,s.sourceV n x := by
    rw [(s.source_total_integrals n).2]
    dsimp [PositiveLocalSequence.massV]
    field_simp
  constructor
  · simpa only [heU] using hmU.const_mul (2*Real.pi)
  · simpa only [heV] using hmV.const_mul (2*Real.pi)

/-- Exact core mass lower bounds and tail upper bounds for both sources
on one fixed rescaled ball of the same actual extracted sequence. -/
theorem TightPeakLimit.core_tail_masses {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) {ε : ℝ} (hε : 0<ε) :
    ∃K≥1,∀ᶠn in atTop,
      (2*Real.pi*(2*(1+T.κ))-2*ε≤∫x in closedBall (0:Plane) K,T.localSequence.sourceU n x) ∧
      (2*Real.pi*(2*(1+T.κ⁻¹))-2*ε≤∫x in closedBall (0:Plane) K,T.localSequence.sourceV n x) ∧
      (∫x in (closedBall (0:Plane) K)ᶜ,T.localSequence.sourceU n x)≤ε ∧
      (∫x in (closedBall (0:Plane) K)ᶜ,T.localSequence.sourceV n x)≤ε := by
  let s := T.localSequence
  obtain ⟨K,hK,ht⟩ := s.ordinary_tightness_components T.tightness ε hε
  have hu := T.total_source_limits.1.eventually (lt_mem_nhds (show
    2*Real.pi*(2*(1+T.κ))-ε<2*Real.pi*(2*(1+T.κ)) by linarith))
  have hv := T.total_source_limits.2.eventually (lt_mem_nhds (show
    2*Real.pi*(2*(1+T.κ⁻¹))-ε<2*Real.pi*(2*(1+T.κ⁻¹)) by linarith))
  refine ⟨K,hK,?_⟩
  filter_upwards [ht,hu,hv] with n hn hnu hnv
  have hsU := integral_add_compl (s:=closedBall (0:Plane) K) measurableSet_closedBall
    (s.truncated_sources_integrable n).1
  have hsV := integral_add_compl (s:=closedBall (0:Plane) K) measurableSet_closedBall
    (s.truncated_sources_integrable n).2
  exact ⟨by linarith [hn.1],by linarith [hn.2],hn.1,hn.2⟩

end PlanarArxiv.Multicore
