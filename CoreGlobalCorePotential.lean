import ResidualPhysicalPotential
import ResidualCorePotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- Physical perturbations of size C0/p remain on the genuinely bounded
normalized segment. This applies even when the positive-part threshold is crossed. -/
theorem uniform_core_shifted_potential {k₀ k₁ m l u R K E C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hR : 0 ≤ R) (hK : 0 ≤ K) (hE : 0 ≤ E) (hC₀ : 0 ≤ C₀) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 ≤ p ∧ 2 ≤ κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let ε := Real.exp (-(p*concentrationRate κ))
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      ∀ r eV eU hV hU : ℝ, 0 ≤ r → r ≤ R/δ →
      |eV| ≤ K*(δ*r+ε^(m-2)) → |eU| ≤ K*(δ*r+ε^(m-2)) →
      |hV| ≤ C₀/p → |hU| ≤ C₀/p →
      δ^2*(|p*(max ((B/p)*(p+a.v r+eV)+hV) 0)^(p-1)|+
        |(κ*p)*(max ((A/(κ*p))*(κ*p+a.u r+eU)+hU) 0)^(κ*p-1)|) ≤
        C*(1+r)^(-m) := by
  let b : ℝ := Real.exp (-(2*E+2/k₀+2*k₁+1))
  have hb : 0 < b := Real.exp_pos _
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  let H : ℝ := K*(R+1)+(1+k₁)*C₀/b
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨P,C,hP,hC,h⟩ := uniform_physical_potential_bounds hJ hk₀ hk hm hH hE
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,ha⟩ := h p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,?_⟩
  intro a
  dsimp only
  intro r eV eU hV hU hr hrR heV heU hhV hhU
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  let A := amplitudeU p (κ*p) L
  let B := amplitudeV p (κ*p) L
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hq0 : 0 < κ*p := mul_pos hk0 hp0
  have hlam : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp0.le hlam))
  have hδ : 0 < δ := Real.exp_pos _
  have heV' := core_perturbation_bounded hδ hr hrR hK hε hε1 (show 0 ≤ m-2 by linarith) heV
  have heU' := core_perturbation_bounded hδ hr hrR hK hε hε1 (show 0 ≤ m-2 by linarith) heU
  obtain ⟨hbA,hbB⟩ := (uniform_compact_amplitude_lower k₀ k₁ E hk₀ hk hE).2
    p κ (concentrationRate κ) ell hp2 hq2 hκ hlam hell
  have hA : 0 < A := hb.trans_le hbA
  have hB : 0 < B := hb.trans_le hbB
  have hv : |(p/B)*hV| ≤ (1+k₁)*C₀/b := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hp0.le hB.le)]
    calc
      _ ≤ (p/B)*(C₀/p) := mul_le_mul_of_nonneg_left hhV (by positivity)
      _ = C₀/B := by field_simp
      _ ≤ C₀/b := div_le_div_of_nonneg_left hC₀ hb hbB
      _ ≤ (1+k₁)*C₀/b := div_le_div_of_nonneg_right (by nlinarith) hb.le
  have hu : |((κ*p)/A)*hU| ≤ (1+k₁)*C₀/b := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hq0.le hA.le)]
    calc
      _ ≤ ((κ*p)/A)*(C₀/p) := mul_le_mul_of_nonneg_left hhU (by positivity)
      _ = κ*C₀/A := by field_simp
      _ ≤ κ*C₀/b := div_le_div_of_nonneg_left (mul_nonneg hk0.le hC₀) hb hbA
      _ ≤ (1+k₁)*C₀/b := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hκ.2] : κ ≤ 1+k₁) hC₀) hb.le
  have hEV : |eV+(p/B)*hV| ≤ H := (abs_add_le _ _).trans (add_le_add heV' hv)
  have hEU : |eU+((κ*p)/A)*hU| ≤ H := (abs_add_le _ _).trans (add_le_add heU' hu)
  have hh := (ha a r (eV+(p/B)*hV) (eU+((κ*p)/A)*hU) hr hEV hEU).2
  dsimp only [physicalPotentialFromV,physicalPotentialFromU] at hh
  have hvEq : (B/p)*(p+(a.v r+(eV+(p/B)*hV))) = (B/p)*(p+a.v r+eV)+hV := by field_simp; ring
  have huEq : (A/(κ*p))*(κ*p+(a.u r+(eU+((κ*p)/A)*hU))) =
      (A/(κ*p))*(κ*p+a.u r+eU)+hU := by field_simp; ring
  change δ^2*_ ≤ _ at hh ⊢
  dsimp only [A,B,L] at hvEq huEq
  rw [hvEq,huEq] at hh
  exact hh

end RadialPower.Residual
