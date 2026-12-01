import ReversePohozaevFiniteMassBounded
import ReversePohozaevEntireMassIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual entire finite-mass exponential system satisfies the mass
hyperbola without radial symmetry or a global boundedness premise. -/
theorem actual_finite_mass_entire_pair_mass_identity {u v:E→ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hpu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x=>Real.exp (u x)))
    (hiv:Integrable (fun x=>Real.exp (v x))) :
    ((∫y,Real.exp (v y))/(2*Real.pi))*((∫y,Real.exp (u y))/(2*Real.pi)) =
      2*(((∫y,Real.exp (v y))/(2*Real.pi))+((∫y,Real.exp (u y))/(2*Real.pi))) := by
  obtain ⟨Mu,Mv,_hMu,_hMv,hbu,hbv⟩ := actual_finite_mass_entire_pair_bounded hu hv hpu hpv hiu hiv
  exact actual_bounded_entire_pair_mass_identity hu hv hpu hpv hiu hiv hbu hbv

end RadialPower.ReversePohozaev
