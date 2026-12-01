import ProjectionPhysicalRemainder
import ProjectionActualSpatialFourthJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial

/-- Multiplying the true jets of a pair by nonnegative prefactors
preserves their summed estimate with the common prefactor bound. -/
theorem physical_prefactor_four_jet_bound {f g : Plane → ℝ} {x : Plane}
    {a b H T : ℝ} (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haH : a ≤ H) (hbH : b ≤ H) (hH : 0 ≤ H)
    (hj : ∀ n ≤ 4, ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ ≤ T) :
    ContDiffAt ℝ 4 (fun y => a*f y) x ∧ ContDiffAt ℝ 4 (fun y => b*g y) x ∧
    ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (fun y => a*f y) x‖+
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
theorem actual_physical_remainder_four_jets {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      let lam := concentrationRate κ
      let L := p*lam+ell
      let δ := Real.exp (-L)
      let eps := Real.exp (-(p*lam))
      let U := fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*
        logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)
      let V := fun y : Plane => (amplitudeV p (κ*p) L/p)*
        logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)
      ContDiffAt ℝ 4 U x ∧ ContDiffAt ℝ 4 V x ∧
      ∀ n ≤ 4, ‖iteratedFDeriv ℝ n U x‖+‖iteratedFDeriv ℝ n V x‖ ≤ C*eps^(m-2)/p := by
  obtain ⟨P₀,D,hP₀,hD,hsp⟩ := uniform_actual_spatial_remainder_four_jets (R := R) hJ hk₀ hm hd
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
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < κ*p := by linarith
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a ξ x hdx hxR
  dsimp only
  obtain ⟨hu,hv,hjets⟩ := hactual a _ hδ hδd ξ x hdx hxR
  have hh := physical_prefactor_four_jet_bound hu hv (div_pos hU hq0).le (div_pos hV hp0).le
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
