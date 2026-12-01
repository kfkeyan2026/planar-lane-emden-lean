import TransportActualTailTaylor
import TransportUniformTailMixed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

/-- Actual initial-parameter Taylor remainders of the original finite
tails are quadratic uniformly in the radial C2 norm. -/
theorem ExpansionParameterInterval.uniform_reciprocal_tail_initial_taylor
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) :
    ∃ δ ε C : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < C ∧
      ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ ρ ∈ Ioc 0 δ, ∀ h : ℝ, |h| ≤ ε →
      let RU := fun r => finiteValueTailU (ρ,(κ,s+h)) r-finiteValueTailU (ρ,(κ,s)) r-
        h*deriv (fun τ => finiteValueTailU (ρ,(κ,τ)) r) s
      let RV := fun r => finiteValueTailV (ρ,(κ,s+h)) r-finiteValueTailV (ρ,(κ,s)) r-
        h*deriv (fun τ => finiteValueTailV (ρ,(κ,τ)) r) s
      ContDiffOn ℝ 2 RU (Ioi 1) ∧ ContDiffOn ℝ 2 RV (Ioi 1) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j RU r|+|iteratedDeriv j RV r| ≤ C*h^2*r^(2-m-(j:ℝ)) := by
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
  obtain ⟨K,hK,htail⟩ := actual_tail_quadratic_two_jet_of_source_bounds hm
  obtain ⟨_T,_hT,hregActual⟩ := actual_tail_parameter_jets_of_source_bounds hm
  have hT := htail D hD.le S hS hconv hvalid hreg hcont hbound
  have hA := hregActual 1 D hD.le S hS hconv hvalid hreg hcont hbound
  let ε : ℝ := min 1 (min ((l-L)/2) ((U-u)/2))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by linarith) (by linarith))
  refine ⟨d/2,ε,K*D,half_pos hd,hε,mul_pos hK hD,?_⟩
  intro κ hκ₀ s hs₀ ρ hρ h hh
  have hz : (ρ,(κ,s)) ∈ S := by
    refine ⟨⟨hρ.1,hρ.2.trans_lt (by linarith)⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact hak.trans_le hκ₀.1
    · exact hκ₀.2.trans_lt hkb
    · exact hLl.trans_le hs₀.1
    · exact hs₀.2.trans_lt huU
  have hhl : |h| ≤ (l-L)/2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhu : |h| ≤ (U-u)/2 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw : (ρ,(κ,s+h)) ∈ S := by
    refine ⟨hz.1,hz.2.1,?_,?_⟩
    · linarith [(abs_le.mp hhl).1,hs₀.1]
    · linarith [(abs_le.mp hhu).2,hs₀.2]
  have hvec : (ρ,(κ,s+h))-(ρ,(κ,s)) = h • ((0,(0,1)):ℝ×(ℝ×ℝ)) := by
    simp only [Prod.sub_def,Prod.smul_mk,sub_self,add_sub_cancel_left,smul_eq_mul,mul_zero,mul_one]
  have hn : ‖(ρ,(κ,s+h))-(ρ,(κ,s))‖ = |h| := by
    rw [hvec,norm_smul]
    norm_num [Prod.norm_def,Real.norm_eq_abs]
  have hnorm : ‖(ρ,(κ,s+h))-(ρ,(κ,s))‖ ≤ 1 := by
    rw [hn]
    exact hh.trans (min_le_left _ _)
  have hfinal := hT (ρ,(κ,s)) hz (ρ,(κ,s+h)) hw hnorm
  let RU := fun r => finiteValueTailU (ρ,(κ,s+h)) r-finiteValueTailU (ρ,(κ,s)) r-
    h*deriv (fun τ => finiteValueTailU (ρ,(κ,τ)) r) s
  let RV := fun r => finiteValueTailV (ρ,(κ,s+h)) r-finiteValueTailV (ρ,(κ,s)) r-
    h*deriv (fun τ => finiteValueTailV (ρ,(κ,τ)) r) s
  let TU := fun r => finiteValueTailU (ρ,(κ,s+h)) r-finiteValueTailU (ρ,(κ,s)) r-
    fderiv ℝ (fun y => finiteValueTailU y r) (ρ,(κ,s)) ((ρ,(κ,s+h))-(ρ,(κ,s)))
  let TV := fun r => finiteValueTailV (ρ,(κ,s+h)) r-finiteValueTailV (ρ,(κ,s)) r-
    fderiv ℝ (fun y => finiteValueTailV y r) (ρ,(κ,s)) ((ρ,(κ,s+h))-(ρ,(κ,s)))
  have heq (r : ℝ) (hr : 1 ≤ r) : RU r = TU r ∧ RV r = TV r := by
    have hcr := hA r hr (ρ,(κ,s)) hz
    have hc : HasDerivAt (fun τ : ℝ => (ρ,(κ,τ))) (0,(0,1)) s :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have hu := (hcr.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hc
    have hv := (hcr.2.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hc
    simp only [Function.comp_def] at hu hv
    constructor
    · dsimp only [RU,TU]
      rw [hu.deriv,hvec,map_smul]
      rfl
    · dsimp only [RV,TV]
      rw [hv.deriv,hvec,map_smul]
      rfl
  refine ⟨hfinal.1.congr (fun r hr => (heq r hr.le).1),
    hfinal.2.1.congr (fun r hr => (heq r hr.le).2),?_⟩
  intro r hr j hj
  have heU : RU =ᶠ[𝓝 r] TU := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (heq t ht.le).1
  have heV : RV =ᶠ[𝓝 r] TV := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (heq t ht.le).2
  change |iteratedDeriv j RU r|+|iteratedDeriv j RV r| ≤ _
  rw [heU.iteratedDeriv_eq j,heV.iteratedDeriv_eq j]
  have hlast := hfinal.2.2 r hr j hj
  rw [hn,sq_abs] at hlast
  exact hlast

/-- A common positive initial-data neighborhood and p threshold work
for the original-coordinate finite tails and every radial C2 Taylor jet. -/
theorem ExpansionParameterInterval.uniform_original_tail_initial_taylor
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) :
    ∃ P ε C : ℝ, 1 < P ∧ 0 < ε ∧ 0 < C ∧
      ∀ p κ s : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → ∀ h : ℝ, |h| ≤ ε →
      let RU := fun r => originalValueTailU (p,(κ,s+h)) r-originalValueTailU (p,(κ,s)) r-
        h*deriv (fun τ => originalValueTailU (p,(κ,τ)) r) s
      let RV := fun r => originalValueTailV (p,(κ,s+h)) r-originalValueTailV (p,(κ,s)) r-
        h*deriv (fun τ => originalValueTailV (p,(κ,τ)) r) s
      ContDiffOn ℝ 2 RU (Ioi 1) ∧ ContDiffOn ℝ 2 RV (Ioi 1) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j RU r|+|iteratedDeriv j RV r| ≤ C*h^2*r^(2-m-(j:ℝ)) := by
  obtain ⟨δ,ε,C,hδ,hε,hC,hrec⟩ := uniform_reciprocal_tail_initial_taylor hJ hk₀ hk hm
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨max P 2,ε,C,lt_of_lt_of_le (by norm_num) (le_max_right _ _),hε,hC,?_⟩
  intro p κ s hp hκ hs h hh
  obtain ⟨hp1,_hq1,hρδ,_hqδ,_hstart⟩ := hcut p κ s ((le_max_left P 2).trans hp) hκ.1 hs.1
  have hb := hrec κ hκ s hs (1/p) ⟨one_div_pos.mpr (zero_lt_one.trans hp1),hρδ⟩ h hh
  simpa only [originalValueTailU,originalValueTailV,TailOriginalCoordinates.originalToReciprocal,
    ← one_div p] using hb

end RadialPower.Transport
