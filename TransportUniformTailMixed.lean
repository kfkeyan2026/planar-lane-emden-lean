import TransportActualTailMixed
import FiniteTailExpandedRectangle
import FiniteTailCanonicalContinuity
import FiniteTailOriginalUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

/-- Uniform genuine initial-parameter/radial mixed jets of the same finite
tail family. All source derivative bounds are supplied internally. -/
theorem ExpansionParameterInterval.uniform_reciprocal_tail_initial_two_jet
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ, 1 < 1/ρ ∧ 1 < κ/ρ ∧ -(κ/ρ) < s ∧
      let dU := fun r => deriv (fun τ => finiteValueTailU (ρ,(κ,τ)) r) s
      let dV := fun r => deriv (fun τ => finiteValueTailV (ρ,(κ,τ)) r) s
      ContDiffOn ℝ 2 dU (Ioi 1) ∧ ContDiffOn ℝ 2 dV (Ioi 1) ∧
      (∀ r ≥ 1,
        dU r = negativeLogTail (fun t => fderiv ℝ (fun y => finiteSourceMapV y t) (ρ,(κ,s)) (0,(0,1))) r ∧
        dV r = negativeLogTail (fun t => fderiv ℝ (fun y => finiteSourceMapU y t) (ρ,(κ,s)) (0,(0,1))) r) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j dU r|+|iteratedDeriv j dV r| ≤ C*r^(2-m-(j:ℝ)) := by
  obtain ⟨a,b,L,U,ha,hak,hkb,hLl,huU,hI⟩ := hJ.enlarge_rectangle hk₀ hk
  obtain ⟨d₁,D,hd₁,hD,hsource⟩ := hI.uniform_source_parameter_jets ha hm (1+1)
  obtain ⟨d₂,hd₂,hcontinuous⟩ := hI.uniform_source_parameter_directional_continuity ha 1
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff ha (lt_min hd₁ hd₂) L
  let d := min d₁ (min d₂ (1/(P+1)))
  have hd : 0 < d := lt_min hd₁ (lt_min hd₂ (one_div_pos.mpr (by linarith)))
  let S : Set (ℝ×(ℝ×ℝ)) := Ioo (0:ℝ) d ×ˢ (Ioo a b ×ˢ Ioo L U)
  have hS : IsOpen S := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hconv : Convex ℝ S := (convex_Ioo 0 d).prod ((convex_Ioo a b).prod (convex_Ioo L U))
  have hρ₁ (z : ℝ×(ℝ×ℝ)) (hz : z ∈ S) : z.1 ∈ Ioc 0 d₁ :=
    ⟨hz.1.1,hz.1.2.le.trans (min_le_left _ _)⟩
  have hρ₂ (z : ℝ×(ℝ×ℝ)) (hz : z ∈ S) : z.1 ∈ Ioc 0 d₂ :=
    ⟨hz.1.1,hz.1.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hκ (z : ℝ×(ℝ×ℝ)) (hz : z ∈ S) : z.2.1 ∈ Icc a b :=
    ⟨hz.2.1.1.le,hz.2.1.2.le⟩
  have hσ (z : ℝ×(ℝ×ℝ)) (hz : z ∈ S) : z.2.2 ∈ Icc L U :=
    ⟨hz.2.2.1.le,hz.2.2.2.le⟩
  have hvalid : ∀ z ∈ S, 0 < z.1 ∧ 1 < 1/z.1 ∧ 1 < z.2.1/z.1 ∧ -(z.2.1/z.1) < z.2.2 := by
    intro z hz
    have hzP : z.1 < 1/(P+1) :=
      hz.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hp : P ≤ 1/z.1 := by
      apply (le_div_iff₀ hz.1.1).mpr
      have hh := (lt_div_iff₀ (show 0 < P+1 by linarith)).mp hzP
      nlinarith [hz.1.1]
    have hh := hcut (1/z.1) z.2.1 z.2.2 hp (hκ z hz).1 (hσ z hz).1
    refine ⟨hz.1.1,hh.1,?_,?_⟩
    · simpa only [div_eq_mul_inv,one_mul] using hh.2.1
    · simpa only [div_eq_mul_inv,one_mul] using hh.2.2.2.2
  have hreg : ∀ t ≥ 1, ContDiffOn ℝ (1+1) (fun z => finiteSourceMapU z t) S ∧
      ContDiffOn ℝ (1+1) (fun z => finiteSourceMapV z t) S := by
    intro t ht
    constructor
    · intro z hz
      exact ((hsource z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₁ z hz)).2.2 t ht).1.contDiffWithinAt
    · intro z hz
      exact ((hsource z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₁ z hz)).2.2 t ht).2.1.contDiffWithinAt
  have hcont : ∀ n ≤ 1, ∀ z ∈ S, ∀ v,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z v) (Ici 1) ∧
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z v) (Ici 1) := by
    intro n hn z hz v
    have hh := hcontinuous z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₂ z hz) n hn v
    exact ⟨hh.1.mono (Ici_subset_Ici.mpr (by norm_num)),hh.2.mono (Ici_subset_Ici.mpr (by norm_num))⟩
  have hbound : ∀ n ≤ 1+1, ∀ t ≥ 1, ∀ z ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z‖ ≤ D*t^(-m) := by
    intro n hn t ht z hz
    exact ((hsource z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₁ z hz)).2.2 t ht).2.2 n hn
  obtain ⟨K,hK,htail⟩ := actual_tail_initial_two_jet_of_source_bounds hm
  have hh := htail D hD.le S hS hconv hvalid hreg hcont hbound
  refine ⟨d/2,K*D,half_pos hd,mul_pos hK hD,?_⟩
  intro κ hκ₀ s hs₀ ρ hρ
  have hz : (ρ,(κ,s)) ∈ S := by
    refine ⟨⟨hρ.1,hρ.2.trans_lt (by linarith)⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact hak.trans_le hκ₀.1
    · exact hκ₀.2.trans_lt hkb
    · exact hLl.trans_le hs₀.1
    · exact hs₀.2.trans_lt huU
  have hv := hvalid (ρ,(κ,s)) hz
  exact ⟨hv.2.1,hv.2.2.1,hv.2.2.2,hh (ρ,(κ,s)) hz⟩

/-- The same mixed jets in the literal original p,kappa,s coordinates;
the threshold is chosen before all original parameters and radii. -/
theorem ExpansionParameterInterval.uniform_original_tail_initial_two_jet
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧
      let dU := fun r => deriv (fun τ => originalValueTailU (p,(κ,τ)) r) s
      let dV := fun r => deriv (fun τ => originalValueTailV (p,(κ,τ)) r) s
      ContDiffOn ℝ 2 dU (Ioi 1) ∧ ContDiffOn ℝ 2 dV (Ioi 1) ∧
      (∀ r ≥ 1,
        dU r = negativeLogTail (fun t => fderiv ℝ (fun y => finiteSourceMapV y t) (1/p,(κ,s)) (0,(0,1))) r ∧
        dV r = negativeLogTail (fun t => fderiv ℝ (fun y => finiteSourceMapU y t) (1/p,(κ,s)) (0,(0,1))) r) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j dU r|+|iteratedDeriv j dV r| ≤ C*r^(2-m-(j:ℝ)) := by
  obtain ⟨δ,C,hδ,hC,hrec⟩ := uniform_reciprocal_tail_initial_two_jet hJ hk₀ hk hm
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨max P 2,C,lt_of_lt_of_le (by norm_num) (le_max_right _ _),hC,?_⟩
  intro p κ s hp hκ hs
  have hpP : P ≤ p := (le_max_left P 2).trans hp
  obtain ⟨hp1,hq1,hρδ,_hqδ,hstart⟩ := hcut p κ s hpP hκ.1 hs.1
  have hh := (hrec κ hκ s hs (1/p) ⟨one_div_pos.mpr (zero_lt_one.trans hp1),hρδ⟩).2.2.2
  refine ⟨hp1,hq1,hstart,?_⟩
  simpa only [originalValueTailU,originalValueTailV,TailOriginalCoordinates.originalToReciprocal,
    ← one_div p] using hh

end RadialPower.Transport
