import FiniteTailSourceLocal
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- One common physical reciprocal cutoff for an actual fixed-order source
jet on the same compact ratio and central-parameter rectangle. -/
theorem ExpansionParameterInterval.uniform_source_parameter_jet
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hm : 2 < m) (N : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ, 1 < 1/ρ ∧ 1 < κ/ρ ∧ ∀ r ≥ 1,
      ContDiffAt ℝ N (fun z => finiteSourceMapU z r) (ρ,(κ,s)) ∧
      ContDiffAt ℝ N (fun z => finiteSourceMapV z r) (ρ,(κ,s)) ∧
      ‖iteratedFDeriv ℝ N (fun z => finiteSourceMapU z r) (ρ,(κ,s))‖+
        ‖iteratedFDeriv ℝ N (fun z => finiteSourceMapV z r) (ρ,(κ,s))‖ ≤ C*r^(-m) := by
  let Q : ℝ → (ℝ×ℝ) → ℝ → Prop := fun C p ρ => p.2 ∈ Icc l u →
    1 < 1/ρ ∧ 1 < p.1/ρ ∧ ∀ r ≥ 1,
      ContDiffAt ℝ N (fun z => finiteSourceMapU z r) (ρ,p) ∧
      ContDiffAt ℝ N (fun z => finiteSourceMapV z r) (ρ,p) ∧
      ‖iteratedFDeriv ℝ N (fun z => finiteSourceMapU z r) (ρ,p)‖+
        ‖iteratedFDeriv ℝ N (fun z => finiteSourceMapV z r) (ρ,p)‖ ≤ C*r^(-m)
  obtain ⟨δ,C,hδ,hC,hh⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (by
      intro C D hCD p ρ hp hpJ
      obtain ⟨hp1,hq1,hb⟩ := hp hpJ
      refine ⟨hp1,hq1,fun r hr => ?_⟩
      have h := hb r hr
      exact ⟨h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_right hCD
        (Real.rpow_nonneg (zero_le_one.trans hr) _))⟩)
    (by
      intro p hp
      exact finiteSourceMap_local_jet_bound globalSolution N
        (hJ.finite ⟨le_rfl,hJ.ordered.le⟩) (hJ.finite ⟨hJ.ordered.le,le_rfl⟩)
        hm hJ.marginA hJ.marginB (hJ.finite hp.2) (hk₀.trans_le hp.1.1))
  exact ⟨δ,C,hδ,hC,fun κ hκ s hs ρ hρ => hh (κ,s) ⟨hκ,hs⟩ ρ hρ hs⟩

/-- Every jet up to a prescribed finite order uses the same cutoff and
constant; these are actual Frechet jets of the literal finite sources. -/
theorem ExpansionParameterInterval.uniform_source_parameter_jets
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hm : 2 < m) (N : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ, 1 < 1/ρ ∧ 1 < κ/ρ ∧ ∀ r ≥ 1,
      ContDiffAt ℝ N (fun z => finiteSourceMapU z r) (ρ,(κ,s)) ∧
      ContDiffAt ℝ N (fun z => finiteSourceMapV z r) (ρ,(κ,s)) ∧
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n (fun z => finiteSourceMapU z r) (ρ,(κ,s))‖+
        ‖iteratedFDeriv ℝ n (fun z => finiteSourceMapV z r) (ρ,(κ,s))‖ ≤ C*r^(-m) := by
  classical
  choose d C hd hC hb using fun n : Fin (N+1) => hJ.uniform_source_parameter_jet hk₀ hm n
  have hcommon : ∀ a : Finset (Fin (N+1)), ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧
      ∀ n ∈ a, δ ≤ d n ∧ C n ≤ D := by
    intro a
    induction a using Finset.induction_on with
    | empty => exact ⟨1,1,by norm_num,by norm_num,by simp⟩
    | @insert n a hna ih =>
      obtain ⟨δ,D,hδ,hD,hh⟩ := ih
      refine ⟨min δ (d n),max D (C n),lt_min hδ (hd n),hD.trans_le (le_max_left _ _),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (hh i hi).1,(hh i hi).2.trans (le_max_left _ _)⟩
  obtain ⟨δ,D,hδ,hD,hh⟩ := hcommon Finset.univ
  refine ⟨δ,D,hδ,hD,?_⟩
  intro κ hκ s hs ρ hρ
  have htop := hb ⟨N,by omega⟩ κ hκ s hs ρ
    ⟨hρ.1,hρ.2.trans (hh _ (Finset.mem_univ _)).1⟩
  refine ⟨htop.1,htop.2.1,fun r hr => ⟨(htop.2.2 r hr).1,(htop.2.2 r hr).2.1,?_⟩⟩
  intro n hn
  have hn' : n < N+1 := by omega
  have h := hb ⟨n,hn'⟩ κ hκ s hs ρ
    ⟨hρ.1,hρ.2.trans (hh _ (Finset.mem_univ _)).1⟩
  exact (h.2.2 r hr).2.2.trans (mul_le_mul_of_nonneg_right
    (hh ⟨n,hn'⟩ (Finset.mem_univ _)).2 (Real.rpow_nonneg (zero_le_one.trans hr) _))

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_source_parameter_jet
#print axioms RadialPower.ExpansionParameterInterval.uniform_source_parameter_jets
