import ProjectionActualSpatialJets
import ProjectionAmplitudeUniform
import ProjectionPhysicalScales

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial

/-- The concentration rate defined in the manuscript. -/
def concentrationRate (κ : ℝ) : ℝ := κ/(2*(1+κ))

theorem concentrationRate_compact_bounds {k₀ k₁ κ : ℝ}
    (hk₀ : 0 < k₀) (hκ : κ ∈ Icc k₀ k₁) :
    0 < k₀/(2*(1+k₁)) ∧ k₀/(2*(1+k₁)) ≤ concentrationRate κ ∧
      concentrationRate κ ≤ 1/2 := by
  have hk : 0 < κ := hk₀.trans_le hκ.1
  have hk₁ : 0 < k₁ := hk.trans_le hκ.2
  have hd : 0 < 2*(1+κ) := by positivity
  have hd₁ : 0 < 2*(1+k₁) := by positivity
  refine ⟨by positivity,?_,?_⟩
  · unfold concentrationRate
    calc
      k₀/(2*(1+k₁)) ≤ κ/(2*(1+k₁)) := div_le_div_of_nonneg_right hκ.1 hd₁.le
      _ ≤ κ/(2*(1+κ)) := div_le_div_of_nonneg_left hk.le hd (by linarith [hκ.2])
  · unfold concentrationRate
    apply (div_le_iff₀ hd).mpr
    linarith

/-- Multiplying the true jets of a pair by nonnegative prefactors
preserves their summed estimate with the common prefactor bound. -/
theorem physical_prefactor_jet_bound {f g : Plane → ℝ} {x : Plane}
    {a b H T : ℝ} (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haH : a ≤ H) (hbH : b ≤ H) (hH : 0 ≤ H)
    (hj : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ ≤ T) :
    ContDiffAt ℝ 3 (fun y => a*f y) x ∧ ContDiffAt ℝ 3 (fun y => b*g y) x ∧
    ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (fun y => a*f y) x‖+
      ‖iteratedFDeriv ℝ n (fun y => b*g y) x‖ ≤ H*T := by
  refine ⟨contDiffAt_const.mul hf,contDiffAt_const.mul hg,?_⟩
  intro n hn
  have hfn : ContDiffAt ℝ n f x := hf.of_le (by exact_mod_cast hn)
  have hgn : ContDiffAt ℝ n g x := hg.of_le (by exact_mod_cast hn)
  change ‖iteratedFDeriv ℝ n (fun y => a • f y) x‖+
    ‖iteratedFDeriv ℝ n (fun y => b • g y) x‖ ≤ H*T
  rw [iteratedFDeriv_const_smul_apply' hfn,iteratedFDeriv_const_smul_apply' hgn,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb]
  calc
    _ ≤ H*‖iteratedFDeriv ℝ n f x‖+H*‖iteratedFDeriv ℝ n g x‖ :=
      add_le_add (mul_le_mul_of_nonneg_right haH (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hbH (norm_nonneg _))
    _ = H*(‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖) := by ring
    _ ≤ H*T := mul_le_mul_of_nonneg_left (hj n hn) hH

/-- The literal physical remainders with the defined amplitudes,
concentration rate and scale have true spatial jets O(epsilon^(m-2)/p),
uniformly on every translated annulus and the original parameter box. -/
theorem actual_physical_remainder_three_jets {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      let lam := concentrationRate κ
      let L := p*lam+ell
      let δ := Real.exp (-L)
      let eps := Real.exp (-(p*lam))
      let U := fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*
        logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)
      let V := fun y : Plane => (amplitudeV p (κ*p) L/p)*
        logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)
      ContDiffAt ℝ 3 U x ∧ ContDiffAt ℝ 3 V x ∧
      ∀ n ≤ 3, ‖iteratedFDeriv ℝ n U x‖+‖iteratedFDeriv ℝ n V x‖ ≤ C*eps^(m-2)/p := by
  obtain ⟨P₀,D,hP₀,hD,hsp⟩ := uniform_actual_spatial_remainder_jets (R := R) hJ hk₀ hm hd
  obtain ⟨P₁,_B,A,hP₁,_hB,hA,hamp⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hlow : 0 < k₀/(2*(1+k₁)) := by positivity
  obtain ⟨P₂,hP₂,hscale⟩ := uniform_physical_scale_small (E := E) hlow hd
  let C := A*D*Real.exp ((m-2)*E)
  refine ⟨max P₀ (max P₁ P₂),C,hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨hp1,hq1,hstart,hactual⟩ := hsp p κ s hp₀ hκ hs
  obtain ⟨_hlow,hlam,hupper⟩ := concentrationRate_compact_bounds hk₀ hκ
  obtain ⟨_hp,_hq,hU,hV,_hUB,_hVB,hUA,hVA⟩ := hamp p κ (concentrationRate κ) ell hp₁ hκ hupper hell
  obtain ⟨hδ,hδd⟩ := hscale p (concentrationRate κ) ell hp₂ hlam hell
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < κ*p := zero_lt_one.trans hq1
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a ξ x hdx hxR
  dsimp only
  obtain ⟨hu,hv,hjets⟩ := hactual a _ hδ hδd ξ x hdx hxR
  have hh := physical_prefactor_jet_bound hu hv (div_pos hU hq0).le (div_pos hV hp0).le
    hUA hVA (div_pos hA hp0).le hjets
  refine ⟨hh.1,hh.2.1,?_⟩
  intro n hn
  have he := physical_scale_power_bound (p := p) (lam := concentrationRate κ) hell (sub_pos.mpr hm).le
  calc
    _ ≤ (A/p)*(D*(Real.exp (-(p*concentrationRate κ+ell)))^(m-2)) := hh.2.2 n hn
    _ ≤ (A/p)*(D*(Real.exp ((m-2)*E)*(Real.exp (-(p*concentrationRate κ)))^(m-2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hD.le) (div_pos hA hp0).le
    _ = C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by dsimp [C]; ring

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.concentrationRate_compact_bounds
#print axioms RadialPower.ProjectionCell.physical_prefactor_jet_bound
#print axioms RadialPower.ProjectionCell.actual_physical_remainder_three_jets
