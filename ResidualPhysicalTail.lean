import ResidualRescaledDecay
import ResidualPhysicalPower
import FiniteExpansionArgumentDecayUniform
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The actual finite-profile source, with the literal amplitudes and scale,
is uniformly small away from its own center. The source decay is proved
from the parameter interval, not supplied as an assumption. -/
theorem uniform_physical_source_tail {k₀ k₁ m l u E ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hE : 0 ≤ E) (hρ : 0 < ρ) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let ε := Real.exp (-(p*concentrationRate κ))
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      ∀ d : ℝ, ρ ≤ d →
        (max ((B/p)*(p+a.v (d/δ))) 0)^p+
          (max ((A/(κ*p))*((κ*p)+a.u (d/δ))) 0)^(κ*p) ≤ C*ε^(m-2)/p := by
  obtain ⟨P₁,S,hP₁,hS,hdec⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 0 (H:=0) le_rfl
  obtain ⟨P₂,_D,H,_hP₂,_hD,hH,hamp⟩ := actual_amplitudes_uniform_prefactors
    hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  let C := (H*S*ρ^(-m))*Real.exp ((m-2)*E)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp1,hq1,_hNp,_hNq,_hfp,_hfq,hsource⟩ :=
    hdec p κ s ((le_max_left _ _).trans hp) hκ hs
  obtain ⟨_,_,hupper⟩ := concentrationRate_compact_bounds hk₀ hκ
  obtain ⟨_,_,hA,hB,_,_,hAp,hBp⟩ :=
    hamp p κ (concentrationRate κ) ell ((le_max_right _ _).trans hp) hκ hupper hell
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < κ*p := zero_lt_one.trans hq1
  refine ⟨hp1,hq1,?_⟩
  intro a
  dsimp only
  intro d hd
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  have hd0 : 0 < d := hρ.trans_le hd
  have hsrc := hsource a 0 le_rfl (d/δ) (div_nonneg hd0.le hδ.le) 0 0 (by simp) (by simp)
  simp only [iteratedDeriv_zero,add_zero] at hsrc
  have hb := physical_source_pair_tail p H S δ ρ d m
    (amplitudeU p (κ*p) L/(κ*p)) (amplitudeV p (κ*p) L/p)
    (powerSource p (a.v (d/δ))) (powerSource (κ*p) (a.u (d/δ)))
    hp0 hH.le hS.le hδ hρ hd hm.le (div_pos hA hq0).le (div_pos hB hp0).le
    hAp hBp hsrc
  have hf := actual_physical_power_factors hp1 hq1 L (a.v (d/δ)) (a.u (d/δ))
  dsimp only at hf
  have hV : 0 ≤ (max ((amplitudeV p (κ*p) L/p)*(p+a.v (d/δ))) 0)^p :=
    Real.rpow_nonneg (le_max_right _ _) _
  have hU : 0 ≤ (max ((amplitudeU p (κ*p) L/(κ*p))*((κ*p)+a.u (d/δ))) 0)^(κ*p) :=
    Real.rpow_nonneg (le_max_right _ _) _
  rw [div_div,div_div,←hf.1,←hf.2.1,abs_of_nonneg hV,abs_of_nonneg hU] at hb
  have hscale := physical_scale_power_bound (p:=p) (lam:=concentrationRate κ) hell (sub_pos.mpr hm).le
  have hcoeff : 0 ≤ H*S*ρ^(-m) := by positivity
  have hb' := hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hscale hcoeff) hp0.le)
  change _ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  convert! hb' using 1
  dsimp [C]
  ring

end RadialPower.Residual
