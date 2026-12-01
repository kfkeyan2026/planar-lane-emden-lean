import LinearPhysicalCellC3
import LinearTranslationDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.ProjectedLinear
open ProjectionCell
local notation "Plane" => RadialLaplacian.Plane

/-- Literal physical translations of the actually constructed finite cells
satisfy the true local linearized system on the whole plane. -/
theorem actual_physical_translations_PDE {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 2 < p) (hq : 2 < q) (L : ℝ) (ξ e : Plane) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    let Tu := fun x : Plane => (p*δ)*fderiv ℝ U x e
    let Tv := fun x : Plane => (p*δ)*fderiv ℝ V x e
    ContDiff ℝ 2 Tu ∧ ContDiff ℝ 2 Tv ∧ ∀x : Plane,
      -Laplacian.laplacian Tu x = p*(max (V x) 0)^(p-1)*Tv x ∧
      -Laplacian.laplacian Tv x = q*(max (U x) 0)^(q-1)*Tu x := by
  dsimp only
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances hp1 hq1 L
  have hP := actual_physical_cell_equations a hp1 hq1 hA hB (Real.exp_pos _) ξ hbalU hbalV
  have hC := actual_physical_cells_C3 a hp hq (amplitudeU p q L) (amplitudeV p q L)
    (Real.exp_pos (-L)) ξ
  have hU := scaled_translation_linearized hp1 hC.1 (hC.2.of_le (by norm_num))
    (fun x => (hP.2.2 x).1) (p*Real.exp (-L)) e
  have hV := scaled_translation_linearized hq1 hC.2 (hC.1.of_le (by norm_num))
    (fun x => (hP.2.2 x).2) (p*Real.exp (-L)) e
  exact ⟨hU.1,hV.1,fun x => ⟨hU.2 x,hV.2 x⟩⟩
end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.actual_physical_translations_PDE
