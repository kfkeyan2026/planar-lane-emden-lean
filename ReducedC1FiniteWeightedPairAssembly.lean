import ReducedWeightedMovingJet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RadialPower.ReducedEquations

/-- The normalized coefficient c is already p times the physical coefficient.
Only a neighborhood identity with the actual field is needed; the derivative
is transferred from the proven error expansion to the literal finite sum. -/
theorem finite_normalized_field_jet_error
    {Y ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    (F g e : ι → ℝ → Y) (c : ι → ℝ → ℝ)
    (c' : ι → ℝ) (g' e' : ι → Y)
    (hc : ∀ j, HasDerivAt (c j) (c' j) 0)
    (hg : ∀ j, HasDerivAt (g j) (g' j) 0)
    (he : ∀ j, HasDerivAt (e j) (e' j) 0)
    {p a de dc M : ℝ} (hp : 0 < p) (hde : 0 ≤ de) (hdc : 0 ≤ dc) (hM : 0 ≤ M)
    (hidentity : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, F j t = e j t+(c j t/p) • g j t)
    (heb : ∀ j, ‖e j 0‖+‖e' j‖ ≤ de)
    (hcb : ∀ j, |c j 0-a|+|c' j| ≤ dc)
    (hgb : ∀ j, ‖g j 0‖+‖g' j‖ ≤ M) :
    let H := fun t : ℝ => p • (∑ j, F j t)-a • (∑ j, g j t)
    HasDerivAt H (∑ j, (p • e' j+c' j • g j 0+(c j 0-a) • g' j)) 0 ∧
      ‖H 0‖+‖deriv H 0‖ ≤ (Fintype.card ι : ℝ)*(p*de+M*dc) := by
  classical
  dsimp only
  have hh := finite_weighted_moving_jet_error c g e c' g' e' hc hg he
    hp.le hde hdc hM heb hcb hgb
  dsimp only at hh
  have heq : (fun t : ℝ => p • (∑ j, F j t)-a • (∑ j, g j t)) =ᶠ[𝓝 0]
      (fun t : ℝ => ∑ j, (p • e j t+(c j t-a) • g j t)) := by
    filter_upwards [hidentity] with t ht
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ht j,smul_add,smul_smul]
    have hp' : p*(c j t/p)=c j t := by field_simp
    rw [hp',sub_smul]
    module
  have hd := hh.1.congr_of_eventuallyEq heq
  refine ⟨hd,?_⟩
  have hzero : p • (∑ j,F j 0)-a • (∑ j,g j 0) =
      ∑ j,(p • e j 0+(c j 0-a) • g j 0) := heq.self_of_nhds
  rw [hzero,hd.deriv,← hh.1.deriv]
  exact hh.2

private theorem pair_norm_le_sum {Y : Type*} [NormedAddCommGroup Y] (u v : Y) :
    ‖(u,v)‖ ≤ ‖u‖+‖v‖ := by
  exact max_le (le_add_of_nonneg_right (norm_nonneg v))
    (le_add_of_nonneg_left (norm_nonneg u))

/-- Two physical fields share one leading geometric pair. Both true
derivatives and their full product-norm error are retained. -/
theorem finite_normalized_pair_jet_error
    {Y ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    (FU FV g eU eV : ι → ℝ → Y) (cU cV : ι → ℝ → ℝ)
    (cU' cV' : ι → ℝ) (g' eU' eV' : ι → Y)
    (hcU : ∀ j, HasDerivAt (cU j) (cU' j) 0)
    (hcV : ∀ j, HasDerivAt (cV j) (cV' j) 0)
    (hg : ∀ j, HasDerivAt (g j) (g' j) 0)
    (heU : ∀ j, HasDerivAt (eU j) (eU' j) 0)
    (heV : ∀ j, HasDerivAt (eV j) (eV' j) 0)
    {p aU aV de dc M : ℝ} (hp : 0 < p) (hde : 0 ≤ de) (hdc : 0 ≤ dc) (hM : 0 ≤ M)
    (hidentityU : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, FU j t = eU j t+(cU j t/p) • g j t)
    (hidentityV : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, FV j t = eV j t+(cV j t/p) • g j t)
    (heUb : ∀ j, ‖eU j 0‖+‖eU' j‖ ≤ de)
    (heVb : ∀ j, ‖eV j 0‖+‖eV' j‖ ≤ de)
    (hcUb : ∀ j, |cU j 0-aU|+|cU' j| ≤ dc)
    (hcVb : ∀ j, |cV j 0-aV|+|cV' j| ≤ dc)
    (hgb : ∀ j, ‖g j 0‖+‖g' j‖ ≤ M) :
    let HU := fun t : ℝ => p • (∑ j, FU j t)-aU • (∑ j, g j t)
    let HV := fun t : ℝ => p • (∑ j, FV j t)-aV • (∑ j, g j t)
    let DU := ∑ j, (p • eU' j+cU' j • g j 0+(cU j 0-aU) • g' j)
    let DV := ∑ j, (p • eV' j+cV' j • g j 0+(cV j 0-aV) • g' j)
    HasDerivAt HU DU 0 ∧ HasDerivAt HV DV 0 ∧
      HasDerivAt (fun t => (HU t,HV t)) (DU,DV) 0 ∧
      (‖HU 0‖+‖deriv HU 0‖)+(‖HV 0‖+‖deriv HV 0‖) ≤
        2*(Fintype.card ι : ℝ)*(p*de+M*dc) ∧
      ‖(HU 0,HV 0)‖+‖deriv (fun t => (HU t,HV t)) 0‖ ≤
        2*(Fintype.card ι : ℝ)*(p*de+M*dc) := by
  dsimp only
  have hU := finite_normalized_field_jet_error FU g eU cU cU' g' eU'
    hcU hg heU hp hde hdc hM hidentityU heUb hcUb hgb
  have hV := finite_normalized_field_jet_error FV g eV cV cV' g' eV'
    hcV hg heV hp hde hdc hM hidentityV heVb hcVb hgb
  dsimp only at hU hV
  have hpair := hU.1.prodMk hV.1
  refine ⟨hU.1,hV.1,hpair,by linarith [hU.2,hV.2],?_⟩
  rw [hpair.deriv,← hU.1.deriv,← hV.1.deriv]
  have hnorm0 := pair_norm_le_sum (p • (∑ j,FU j 0)-aU • (∑ j,g j 0))
    (p • (∑ j,FV j 0)-aV • (∑ j,g j 0))
  have hnorm1 := pair_norm_le_sum
    (deriv (fun t : ℝ => p • (∑ j,FU j t)-aU • (∑ j,g j t)) 0)
    (deriv (fun t : ℝ => p • (∑ j,FV j t)-aV • (∑ j,g j t)) 0)
  linarith [hU.2,hV.2]

end RadialPower.ReducedEquations
