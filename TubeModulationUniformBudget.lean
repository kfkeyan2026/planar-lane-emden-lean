import TubeModulationQuantitativeZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RadialPower.TubeModulation

/-- One fixed small radius r0/p controls the whole scaled contraction
ball M*d. All constants precede p and the actual discrepancy d. -/
theorem exists_uniform_modulation_budget {B C₀ C₁:ℝ}
    (hB:0≤B) (hC₀:0≤C₀) (hC₁:0≤C₁) :
    ∃M r₀ e:ℝ,0<M ∧0<r₀ ∧0<e ∧2*B*C₀≤M ∧
      ∀p d:ℝ,p*d≤r₀→B*(e+C₁*p*(1+M)*d)≤(1/2:ℝ) := by
  let M:=2*B*C₀+1
  have hM:0<M:=by dsimp only [M]; positivity
  let e:=1/(4*(B+1))
  have he:0<e:=by dsimp only [e]; positivity
  let r₀:=1/(4*(B+1)*(C₁+1)*(1+M))
  have hr:0<r₀:=by dsimp only [r₀]; positivity
  have hBe:B*e≤1/4:=by
    dsimp only [e]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0<4*(B+1))).mpr
    linarith
  have hBr:B*C₁*(1+M)*r₀≤1/4:=by
    dsimp only [r₀]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0<4*(B+1)*(C₁+1)*(1+M))).mpr
    have hh:0≤(1+M)*(B+C₁+1):=by positivity
    nlinarith
  refine ⟨M,r₀,e,hM,hr,he,by dsimp only [M]; linarith,?_⟩
  intro p d hpd
  have hh:=mul_le_mul_of_nonneg_left hpd (show 0≤B*C₁*(1+M) by positivity)
  nlinarith

end RadialPower.TubeModulation
