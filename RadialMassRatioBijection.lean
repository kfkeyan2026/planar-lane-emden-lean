import RadialMassCoordinateBasic
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

theorem shooting_ratio_pos (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) : 0 < shootingMassRatio family s := by
  rw [shooting_ratio_identity family hs]
  exact div_pos (sub_pos.mpr (shooting_masses_identity family hs).1) (by norm_num)

theorem shooting_ratio_swap (family : ∀ s, Solution s) (s : ℝ) :
    shootingMassRatio family (-s) = 1/shootingMassRatio family s := by
  have hh := solution_family_total_mass_swap family s
  dsimp [shootingMassRatio,shootingMassA,shootingMassB]
  rw [hh.1,hh.2,one_div_div]

theorem shooting_massA_at_right_endpoint (family : ∀ s, Solution s) :
    shootingMassA family (shootingEndpoint family) = 2 := by
  have hs := (finite_mass_parameters_interval family).1
  have hi := solution_family_v_integrable_nonneg family hs.le
  have hp := positive_radial_mass
    (Real.continuous_exp.comp_continuousOn (family (shootingEndpoint family)).equation_v.continuous)
    (fun r _ => Real.exp_pos _) hi
  have he := (shooting_endpoint_masses family).1
  rw [extended_radial_mass_eq_integral hi] at he
  have hh := congrArg ENNReal.toReal he
  have ha0 : 0 ≤ shootingMassA family (shootingEndpoint family) := hp.le
  change (ENNReal.ofReal (shootingMassA family (shootingEndpoint family))).toReal = 2 at hh
  rwa [ENNReal.toReal_ofReal ha0] at hh

theorem shooting_ratio_right_limit (family : ∀ s, Solution s) :
    Tendsto (shootingMassRatio family) (𝓝[<] (shootingEndpoint family)) (𝓝 0) := by
  let S := shootingEndpoint family
  have hS : 0 < S := (finite_mass_parameters_interval family).1
  have hc : ContinuousAt (shootingMassA family) S :=
    solution_family_v_mass_continuousAt family hS
  have hlim : Tendsto (fun s => (shootingMassA family s-2)/2) (𝓝[<] S) (𝓝 0) := by
    have hh := ((hc.sub_const 2).div_const 2).mono_left
      (show 𝓝[<] S ≤ 𝓝 S from inf_le_left)
    simpa only [S,shooting_massA_at_right_endpoint,sub_self,zero_div] using hh
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hS)] with s hslt hspos
  have hj : s ∈ finiteMassParameters family := by
    rw [(finite_mass_parameters_interval family).2]
    have hsp : 0 < s := hspos
    exact ⟨by change -S < s; linarith,hslt⟩
  exact (shooting_ratio_identity family hj).symm

/-- Surjectivity is proved from the actual endpoint limit, mass symmetry,
and the intermediate value theorem. No derivative or inverse is assumed. -/
theorem shooting_ratio_existsUnique (family : ∀ s, Solution s) {k : ℝ} (hk : 0 < k) :
    ∃! s : ℝ, s ∈ finiteMassParameters family ∧ shootingMassRatio family s = k := by
  let S := shootingEndpoint family
  have hS : 0 < S := (finite_mass_parameters_interval family).1
  have hsmall : 0 < min k (1/k) := lt_min hk (one_div_pos.mpr hk)
  have he : ∀ᶠ s in 𝓝[<] S,
      0 < s ∧ s < S ∧ shootingMassRatio family s < min k (1/k) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hS),self_mem_nhdsWithin,
      (shooting_ratio_right_limit family).eventually (gt_mem_nhds hsmall)] with s hs hsS hr
    exact ⟨hs,hsS,hr⟩
  obtain ⟨t,ht0,htS,htr⟩ := he.exists
  have htJ : t ∈ finiteMassParameters family := by
    rw [(finite_mass_parameters_interval family).2]
    exact ⟨by change -S < t; linarith,htS⟩
  have hntJ : -t ∈ finiteMassParameters family :=
    (finite_mass_parameters_symmetric family t).mpr htJ
  have hlow : shootingMassRatio family t < k := htr.trans_le (min_le_left _ _)
  have hhigh : k < shootingMassRatio family (-t) := by
    rw [shooting_ratio_swap]
    exact (lt_one_div (shooting_ratio_pos family htJ) hk).mp
      (htr.trans_le (min_le_right _ _))
  have hI : Icc (-t) t ⊆ finiteMassParameters family := by
    intro x hx
    exact (finite_mass_parameters_ordConnected family).out hntJ htJ hx
  have hc : ContinuousOn (shootingMassRatio family) (Icc (-t) t) :=
    fun x hx => (shooting_ratio_continuousAt family (hI hx)).continuousWithinAt
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc' (by linarith : -t ≤ t) hc ⟨hlow.le,hhigh.le⟩
  refine ⟨s,⟨hI hs,heq⟩,?_⟩
  intro y hy
  exact (shooting_ratio_strictAnti family).injOn hy.1 (hI hs) (hy.2.trans heq.symm)

def massRatioParameter (family : ∀ s, Solution s) (k : ℝ) : ℝ :=
  if hk : 0 < k then Classical.choose (shooting_ratio_existsUnique family hk).exists else 0

theorem massRatioParameter_spec (family : ∀ s, Solution s) {k : ℝ} (hk : 0 < k) :
    massRatioParameter family k ∈ finiteMassParameters family ∧
      shootingMassRatio family (massRatioParameter family k) = k := by
  dsimp [massRatioParameter]
  rw [dif_pos hk]
  exact Classical.choose_spec (shooting_ratio_existsUnique family hk).exists

theorem shooting_ratio_bijOn (family : ∀ s, Solution s) :
    BijOn (shootingMassRatio family) (finiteMassParameters family) (Ioi 0) := by
  refine ⟨fun s hs => shooting_ratio_pos family hs,(shooting_ratio_strictAnti family).injOn,?_⟩
  intro k hk
  exact ⟨massRatioParameter family k,(massRatioParameter_spec family hk).1,
    (massRatioParameter_spec family hk).2⟩

theorem massRatioParameter_unique (family : ∀ s, Solution s) {k s : ℝ}
    (hk : 0 < k) (hs : s ∈ finiteMassParameters family)
    (hr : shootingMassRatio family s = k) : s = massRatioParameter family k :=
  (shooting_ratio_strictAnti family).injOn hs (massRatioParameter_spec family hk).1
    (hr.trans (massRatioParameter_spec family hk).2.symm)

/-- Solving the proved Pohozaev identity and the actual mass ratio gives
the exact masses at the uniquely constructed inverse parameter. -/
theorem massRatioParameter_masses (family : ∀ s, Solution s) {k : ℝ} (hk : 0 < k) :
    shootingMassA family (massRatioParameter family k) = 2*(1+k) ∧
    shootingMassB family (massRatioParameter family k) = 2*(1+1/k) := by
  have hs := massRatioParameter_spec family hk
  have hm := shooting_masses_identity family hs.1
  have ha := shooting_ratio_identity family hs.1
  rw [hs.2] at ha
  have ha' : shootingMassA family (massRatioParameter family k) = 2*(1+k) := by linarith
  refine ⟨ha',?_⟩
  have hb0 : shootingMassB family (massRatioParameter family k) ≠ 0 := ne_of_gt (by linarith [hm.2.1])
  have hratio := (div_eq_iff hb0).mp hs.2
  have he : 2*(1+k) = k*shootingMassB family (massRatioParameter family k) := ha'.symm.trans hratio
  apply mul_right_cancel₀ hk.ne'
  calc
    _ = 2*(1+k) := by linarith [he]
    _ = (2*(1+1/k))*k := by field_simp; ring

end RadialShooting

#print axioms RadialShooting.shooting_ratio_right_limit
#print axioms RadialShooting.shooting_ratio_existsUnique
#print axioms RadialShooting.massRatioParameter
#print axioms RadialShooting.shooting_ratio_bijOn
#print axioms RadialShooting.massRatioParameter_unique
#print axioms RadialShooting.massRatioParameter_masses
