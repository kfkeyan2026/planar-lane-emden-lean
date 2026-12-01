import FiniteExpansionFamilyProfileBounded
import FiniteExpansionProfileCompactC1
import FiniteExpansionFamilyProfileLocalC1
import FiniteExpansionMomentCompactC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def profileC1GaugesBounded (family : ∀ s, RadialShooting.Solution s) (p : ℝ×ℝ) (ρ : ℝ) : Prop :=
  pairRadialLogBounded (fun r => finiteProfileMap ρ p.1 p.2 r-
    ((family p.2).u r,(family p.2).v r)-ρ • correctorPairFamily family p.1 p.2 r) ∧
  pairRadialLogBounded (fun r => deriv (fun σ => finiteProfileMap ρ p.1 σ r) p.2-
    deriv (fun σ => ((family σ).u r,(family σ).v r)) p.2-
    ρ • deriv (fun σ => correctorPairFamily family p.1 σ r) p.2)

theorem profileC1GaugesBounded_eq (family : ∀ s, RadialShooting.Solution s)
    (ρ κ σ : ℝ) (hp : 1 < 1/ρ) (hq : 1 < κ/ρ) :
    profileC1GaugesBounded family (κ,σ) ρ=
      finiteFamilyProfileC1GaugesBounded family κ σ ρ
        (fun s => globalPowerSolution (1/ρ) (κ/ρ) s hp hq) := by
  unfold profileC1GaugesBounded finiteFamilyProfileC1GaugesBounded
  simp_rw [finiteProfileMap_eq ρ κ _ _ hp hq]

theorem finite_profile_C1_bounded_local
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ p : ℝ×ℝ in 𝓝 (κ₀,s), ∀ ρ ∈ Ioc 0 δ,
      (1 < 1/ρ ∧ 1 < p.1/ρ ∧ ∀ r ≥ 0,
        DifferentiableAt ℝ (fun σ => finiteProfileMap ρ p.1 σ r) p.2) ∧
      profileC1GaugesBounded family p ρ ∧
      profileC1Remainder family p ρ ≤ C*ρ^2 := by
  obtain ⟨δ,b,C,hδ,hb,hC,hbκ,hbound⟩ :=
    finite_family_profile_C1_bounded_uniform_local family hs hκ₀
  let ε := min δ (min (1/2) (κ₀/4))
  have hε : 0 < ε := lt_min hδ (lt_min (by norm_num) (by positivity))
  have hlocal : ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ ρ ∈ Ioc 0 ε,
      (1 < 1/ρ ∧ 1 < (κ₀+p.1)/ρ ∧ ∀ r ≥ 0,
        DifferentiableAt ℝ (fun σ => finiteProfileMap ρ (κ₀+p.1) σ r) (s+p.2)) ∧
      profileC1GaugesBounded family (κ₀+p.1,s+p.2) ρ ∧
      profileC1Remainder family (κ₀+p.1,s+p.2) ρ ≤ C*ρ^2 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ×ℝ) (lt_min hb (half_pos hκ₀))] with p hp
    rw [Metric.mem_ball,dist_zero_right] at hp
    have hpb : ‖p‖ ≤ b := hp.le.trans (min_le_left _ _)
    have hpκ : |p.1| ≤ κ₀/2 := (norm_fst_le p).trans (hp.le.trans (min_le_right _ _))
    have hκlower : κ₀/2 ≤ κ₀+p.1 := by have := (abs_le.mp hpκ).1; linarith
    intro ρ hρ
    have hρδ : ρ ≤ δ := hρ.2.trans (min_le_left _ _)
    have hρ1 : ρ ≤ 1/2 := (hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hρκ : ρ ≤ κ₀/4 := (hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hpower : 1 < 1/ρ := (lt_div_iff₀ hρ.1).mpr (by linarith)
    have hq : 1 < (κ₀+p.1)/ρ := (lt_div_iff₀ hρ.1).mpr (by linarith)
    let a := fun σ => globalPowerSolution (1/ρ) ((κ₀+p.1)/ρ) σ hpower hq
    have ha := hbound p hpb ρ ⟨hρ.1,hρδ⟩ a
    refine ⟨⟨hpower,hq,?_⟩,?_,?_⟩
    · intro r hr
      have he : (fun σ => finiteProfileMap ρ (κ₀+p.1) σ r)=
          (fun σ => ((a σ).u r,(a σ).v r)) := by
        funext σ
        exact finiteProfileMap_eq ρ (κ₀+p.1) σ r hpower hq
      rw [he]
      exact ha.1 r hr
    · rw [profileC1GaugesBounded_eq family ρ (κ₀+p.1) (s+p.2) hpower hq]
      exact ha.2.1
    · rw [profileC1Remainder_eq family ρ (κ₀+p.1) (s+p.2) hpower hq]
      exact ha.2.2
  let shift : ℝ×ℝ → ℝ×ℝ := fun p => (p.1-κ₀,p.2-s)
  have ht : Tendsto shift (𝓝 (κ₀,s)) (𝓝 0) := by
    have hc : ContinuousAt shift (κ₀,s) :=
      (continuousAt_fst.sub continuousAt_const).prodMk (continuousAt_snd.sub continuousAt_const)
    have hzero : shift (κ₀,s)=0 := by ext <;> simp [shift]
    simpa only [hzero] using hc.tendsto
  refine ⟨ε,C,hε,hC,?_⟩
  filter_upwards [ht.eventually hlocal] with p hp
  simpa only [shift,add_sub_cancel] using hp

theorem finite_profile_C1_bounded_compact
    (family : ∀ s, RadialShooting.Solution s) {K : Set (ℝ×ℝ)}
    (hK : IsCompact K)
    (hparameters : ∀ p ∈ K, 0 < p.1 ∧ p.2 ∈ finiteMassParameters family) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ K, ∀ ρ ∈ Ioc 0 δ,
      (1 < 1/ρ ∧ 1 < p.1/ρ ∧ ∀ r ≥ 0,
        DifferentiableAt ℝ (fun σ => finiteProfileMap ρ p.1 σ r) p.2) ∧
      profileC1GaugesBounded family p ρ ∧
      profileC1Remainder family p ρ ≤ C*ρ^2 := by
  simpa only [and_assoc] using compact_uniform_positive_quadratic_bound hK
    (fun p ρ => (1 < 1/ρ ∧ 1 < p.1/ρ ∧ ∀ r ≥ 0,
      DifferentiableAt ℝ (fun σ => finiteProfileMap ρ p.1 σ r) p.2) ∧
      profileC1GaugesBounded family p ρ)
    (profileC1Remainder family) (fun p hp => by
      simpa only [and_assoc] using
        finite_profile_C1_bounded_local family (hparameters p hp).2 (hparameters p hp).1)

theorem ExpansionParameterInterval.uniform_profile_C1_bounded_rho
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ,
      (1 < 1/ρ ∧ 1 < κ/ρ ∧ ∀ r ≥ 0,
        DifferentiableAt ℝ (fun σ => finiteProfileMap ρ κ σ r) s) ∧
      profileC1GaugesBounded globalSolution (κ,s) ρ ∧
      profileC1Remainder globalSolution (κ,s) ρ ≤ C*ρ^2 := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := finite_profile_C1_bounded_compact globalSolution
    (K := Icc k₀ k₁ ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨hk₀.trans_le hp.1.1,hJ.finite hp.2⟩)
  exact ⟨δ,C,hδ,hC,fun κ hκ s hs ρ hρ => hbound (κ,s) ⟨hκ,hs⟩ ρ hρ⟩

theorem ExpansionParameterInterval.uniform_profile_C1_bounded
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      (1 < p ∧ 1 < κ*p ∧ ∀ r ≥ 0,
        DifferentiableAt ℝ (fun σ => finiteProfileMap (1/p) κ σ r) s) ∧
      profileC1GaugesBounded globalSolution (κ,s) (1/p) ∧
      profileC1Remainder globalSolution (κ,s) (1/p) ≤ C*(1/p)^2 := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := hJ.uniform_profile_C1_bounded_rho hk₀
  refine ⟨max 2 (1/δ),C,lt_of_lt_of_le (by norm_num) (le_max_left _ _),hC,?_⟩
  intro p hp κ hκ s hs
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_left _ _).trans hp)
  have hp0 : 0 < p := lt_trans (by norm_num) hp1
  have hρδ : 1/p ≤ δ := by
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hp)
    simpa only [mul_comm] using hh
  have hh := hbound κ hκ s hs (1/p) ⟨one_div_pos.mpr hp0,hρδ⟩
  simpa [div_div] using hh

end RadialPower

#print axioms RadialPower.profileC1GaugesBounded_eq
#print axioms RadialPower.finite_profile_C1_bounded_local
#print axioms RadialPower.finite_profile_C1_bounded_compact
#print axioms RadialPower.ExpansionParameterInterval.uniform_profile_C1_bounded_rho
#print axioms RadialPower.ExpansionParameterInterval.uniform_profile_C1_bounded
