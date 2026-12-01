import ReversePohozaevNoAdditionalMassOriginal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace PlanarArxiv.Multicore

/-- The original P-scaled atomic Pohozaev product and the actual upper
heights imply the outer normalized mass inequality. The source masses
need not already equal the masses of the entire profile. -/
theorem outer_source_mass_hyperbola {κ A B γ η θ : ℝ}
    (hk : 0<κ) (hA : 0<A) (hB : 0<B)
    (hprod : γ*η=8*Real.pi*θ)
    (hV : θ≤B*γ) (hU : θ≤A*η) :
    let a := (κ+1)*γ/(4*Real.pi*A)
    let b := (κ+1)*η/(4*Real.pi*κ*B)
    a*b≤2*(a+b) := by
  dsimp only
  have hb : (κ+1)*θ≤κ*B*γ+A*η := by
    have hh := mul_le_mul_of_nonneg_left hV hk.le
    nlinarith only [hh,hU]
  have hden : 0<16*Real.pi^2*κ*A*B := by positivity
  apply (mul_le_mul_iff_left₀ hden).mp
  field_simp [ne_of_gt hA,ne_of_gt hB,ne_of_gt hk,Real.pi_ne_zero]
  calc
    (κ+1)*γ*η = (8*Real.pi)*((κ+1)*θ) := by rw [mul_assoc,hprod]; ring
    _ ≤ (8*Real.pi)*(κ*B*γ+A*η) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end PlanarArxiv.Multicore
