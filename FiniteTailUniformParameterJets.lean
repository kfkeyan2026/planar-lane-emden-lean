import FiniteTailActualParameterJets
import FiniteTailExpandedRectangle
import FiniteTailCanonicalContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Genuine finite-order parameter derivatives of all actual finite
far-field remainders, uniformly on the original closed rectangle. A
strictly larger admissible rectangle supplies the open integration domain. -/
theorem ExpansionParameterInterval.uniform_tail_parameter_jets
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (N : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ, 1 < 1/ρ ∧ 1 < κ/ρ ∧ -(κ/ρ) < s ∧ ∀ r ≥ 1,
      ContDiffAt ℝ N (fun y => finiteValueTailU y r) (ρ,(κ,s)) ∧
      ContDiffAt ℝ N (fun y => finiteValueTailV y r) (ρ,(κ,s)) ∧
      ContDiffAt ℝ N (fun y => finiteRadialTailU y r) (ρ,(κ,s)) ∧
      ContDiffAt ℝ N (fun y => finiteRadialTailV y r) (ρ,(κ,s)) ∧
      ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => finiteValueTailU y r) (ρ,(κ,s))‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteValueTailV y r) (ρ,(κ,s))‖ ≤ C*r^(2-m) ∧
      ‖iteratedFDeriv ℝ n (fun y => finiteRadialTailU y r) (ρ,(κ,s))‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteRadialTailV y r) (ρ,(κ,s))‖ ≤ C*r^(1-m) := by
  obtain ⟨a,b,L,U,ha,hak,hkb,hLl,huU,hI⟩ := hJ.enlarge_rectangle hk₀ hk
  obtain ⟨d₁,D,hd₁,hD,hsource⟩ := hI.uniform_source_parameter_jets ha hm (N+1)
  obtain ⟨d₂,hd₂,hcontinuous⟩ := hI.uniform_source_parameter_directional_continuity ha N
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
  have hreg : ∀ t ≥ 1, ContDiffOn ℝ (N+1) (fun z => finiteSourceMapU z t) S ∧
      ContDiffOn ℝ (N+1) (fun z => finiteSourceMapV z t) S := by
    intro t ht
    constructor
    · intro z hz
      exact ((hsource z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₁ z hz)).2.2 t ht).1.contDiffWithinAt
    · intro z hz
      exact ((hsource z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₁ z hz)).2.2 t ht).2.1.contDiffWithinAt
  have hcont : ∀ n ≤ N, ∀ z ∈ S, ∀ v,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z v) (Ici 1) ∧
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z v) (Ici 1) := by
    intro n hn z hz v
    have hh := hcontinuous z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₂ z hz) n hn v
    exact ⟨hh.1.mono (Ici_subset_Ici.mpr (by norm_num)),hh.2.mono (Ici_subset_Ici.mpr (by norm_num))⟩
  have hbound : ∀ n ≤ N+1, ∀ t ≥ 1, ∀ z ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z‖ ≤ D*t^(-m) := by
    intro n hn t ht z hz
    exact ((hsource z.2.1 (hκ z hz) z.2.2 (hσ z hz) z.1 (hρ₁ z hz)).2.2 t ht).2.2 n hn
  obtain ⟨K,hK,htail⟩ := actual_tail_parameter_jets_of_source_bounds hm
  have hh := htail N D hD.le S hS hconv hvalid hreg hcont hbound
  refine ⟨d/2,K*D,half_pos hd,mul_pos hK hD,?_⟩
  intro κ hκ₀ s hs₀ ρ hρ
  have hz : (ρ,(κ,s)) ∈ S := by
    refine ⟨⟨hρ.1,hρ.2.trans_lt (by linarith)⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact hak.trans_le hκ₀.1
    · exact hκ₀.2.trans_lt hkb
    · exact hLl.trans_le hs₀.1
    · exact hs₀.2.trans_lt huU
  have hv := hvalid (ρ,(κ,s)) hz
  exact ⟨hv.2.1,hv.2.2.1,hv.2.2.2,fun r hr => hh r hr (ρ,(κ,s)) hz⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_tail_parameter_jets
