import DiskCompactRatioLimitAlgebra
import DiskCompactRatioMatching

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio
open Matching ProjectionCell ProjectedLinear Geometric

/-- A uniform quantitative bound for the actual central values and physical
source coefficients of all bounded centered matching parameters. -/
theorem centered_physical_uniform_rate {k₀ k₁ D : ℝ}
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hD : 0≤D) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p κ ell t : ℝ,
      P≤p → κ∈Icc k₀ k₁ → |ell|≤D → |t|≤D →
      ∀ hp : 1<p, ∀ hq : 1<κ*p,
      let s := massRatioParameter globalSolution κ+t/p
      let L := p*concentrationRate κ+ell
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      let a := matchedProfile p κ t hp hq
      |s|≤D →
      |A*(1+s/(κ*p))-Real.exp (1/(1+κ))|+|B-Real.exp (κ/(1+κ))|+
        |A*massA a/κ-radialB κ*Real.exp (1/(1+κ))|+
        |B*massB a-radialB κ*Real.exp (κ/(1+κ))| ≤ C*(1+Real.log p)/p := by
  obtain ⟨m,l,u,_hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨Pm,Cm,hPm,hCm,hmass⟩ := actual_matched_masses_uniform_error hJ hk₀ hk hD
  obtain ⟨Pa,Ca,hPa,hCa,hamp⟩ := actual_amplitudes_uniform_log_rate hk₀ hk hD
  obtain ⟨Pb,hPb,hsmall⟩ := actual_amplitudes_uniform_limit hk₀ hk hD 1 (by norm_num)
  let M := Real.exp 1+1
  let K := 2*(1+1/k₀)
  let C := (1+K)*Ca+M*D/k₀+M*(1+1/k₀)*Cm
  have hM : 0<M := by dsimp [M]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨Pa+Pb+Pm+2,C,by positivity,hC,?_⟩
  intro p κ ell t hpP hκ hell ht hp hq s L A B a hs
  have hp0 : 0<p := zero_lt_one.trans hp
  have hk0 : 0<κ := hk₀.trans_le hκ.1
  have hpa : Pa≤p := by linarith
  have hpb : Pb≤p := by linarith
  have hpm : Pm≤p := by linarith
  have haerr := (hamp p κ ell hpa hκ hell).2.2
  have hsmall' := (hsmall p κ ell hpb hκ hell).2.2
  have hmerr := hmass p κ t hpm hκ ht hp hq
  have ha0 : Real.exp (1/(1+κ))≤Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hb0 : Real.exp (κ/(1+κ))≤Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hApos : 0<A := Real.exp_pos _
  have hBpos : 0<B := Real.exp_pos _
  have hAb : |A|≤M := by
    rw [abs_of_pos hApos]
    have he := le_abs_self (A-Real.exp (1/(1+κ)))
    change |A-Real.exp (1/(1+κ))|+|B-Real.exp (κ/(1+κ))|≤1 at hsmall'
    dsimp [M]; linarith [abs_nonneg (B-Real.exp (κ/(1+κ)))]
  have hBb : |B|≤M := by
    rw [abs_of_pos hBpos]
    have he := le_abs_self (B-Real.exp (κ/(1+κ)))
    change |A-Real.exp (1/(1+κ))|+|B-Real.exp (κ/(1+κ))|≤1 at hsmall'
    dsimp [M]; linarith [abs_nonneg (A-Real.exp (1/(1+κ)))]
  obtain ⟨hcA,hcB⟩ := canonical_masses_closed_form hk0
  have hbpos : 0≤radialB κ := by rw [hcB]; positivity
  have hbK : radialB κ≤K := by
    rw [hcB]
    dsimp [K]
    have hh := one_div_le_one_div_of_le hk₀ hκ.1
    linarith
  have hbalance : radialA κ=κ*radialB κ := by rw [hcA,hcB]; field_simp; ring
  rw [hbalance] at hmerr
  have herr := physical_value_mass_error hk₀ hκ.1 hp0 hM.le hD hbpos hbK hAb hBb hs haerr hmerr
  have hlog : 0≤Real.log p := Real.log_nonneg hp.le
  have hden : 0≤M*D/k₀ := by positivity
  have hcoef : 0≤M*(1+1/k₀)*Cm := by positivity
  calc
    _ ≤ (1+K)*(Ca*(1+Real.log p)/p)+M*D/(k₀*p)+M*(1+1/k₀)*(Cm/p) := herr
    _ ≤ (1+K)*(Ca*(1+Real.log p)/p)+(M*D/k₀)*(1+Real.log p)/p+
        (M*(1+1/k₀)*Cm)*(1+Real.log p)/p := by
      have h₁ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hden (by linarith : 1≤1+Real.log p)) hp0.le
      have h₂ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hcoef (by linarith : 1≤1+Real.log p)) hp0.le
      rw [div_div] at h₁
      have h₂' : M*(1+1/k₀)*(Cm/p) ≤ (M*(1+1/k₀)*Cm)*(1+Real.log p)/p := by
        simpa only [mul_div_assoc] using h₂
      linarith
    _ = C*(1+Real.log p)/p := by dsimp [C]; ring

end RadialPower.DiskCompactRatio
