import LinearWeakGreenTesting
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
noncomputable section
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

def cutoffCommutator (χ T : E → ℝ) (x : E) : ℝ :=
  -(2*fderiv ℝ T x (gradient χ x)+Laplacian.laplacian χ x*T x)

theorem negative_laplacian_cutoff {χ T : E → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hT : ContDiff ℝ 2 T) (x : E) :
    -Laplacian.laplacian (fun y => χ y*T y) x =
      χ x*(-Laplacian.laplacian T x)+cutoffCommutator χ T x := by
  have hh := hχ.contDiffAt.laplacian_fun_smul (hT.contDiffAt (x:=x))
  simp only [smul_eq_mul] at hh
  rw [hh]
  dsimp only [cutoffCommutator]
  ring

/-- The actual swapped adjoint tests cancel the local potentials in the
two genuine weak equations. No classical regularity of u,v is assumed.
Integrability of the combined error follows from the weak equations. -/
theorem coupled_weak_cutoff_adjoint_identity {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u v A B Ai Bi h₁ h₂ q χ Tu Tv : E → ℝ}
    (hu : IsH01Poisson Ω (fun x => A x*v x+h₁ x+q x) u)
    (hv : IsH01Poisson Ω (fun x => B x*u x+h₂ x+q x) v)
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω)
    (hTu : ContDiff ℝ 2 Tu) (hTv : ContDiff ℝ 2 Tv)
    (hPu : ∀ x, -Laplacian.laplacian Tu x=Ai x*Tv x)
    (hPv : ∀ x, -Laplacian.laplacian Tv x=Bi x*Tu x)
    (hqi : IntegrableOn (fun x => q x*(χ x*(Tu x+Tv x))) Ω) :
    let Err := fun x => u x*χ x*(Bi x-B x)*Tu x + v x*χ x*(Ai x-A x)*Tv x +
      u x*cutoffCommutator χ Tv x + v x*cutoffCommutator χ Tu x -
      h₁ x*χ x*Tv x-h₂ x*χ x*Tu x
    IntegrableOn Err Ω ∧ (∫ x in Ω, q x*(χ x*(Tu x+Tv x))) = ∫ x in Ω, Err x := by
  dsimp only
  have hgu := weak_green_compact_C2_test hΩ hb hu (hχ.mul hTv) hχc.mul_right
    (tsupport_mul_subset_left.trans hχs)
  have hgv := weak_green_compact_C2_test hΩ hb hv (hχ.mul hTu) hχc.mul_right
    (tsupport_mul_subset_left.trans hχs)
  let Q := fun x => q x*(χ x*(Tu x+Tv x))
  let Lu := fun x => u x*(-Laplacian.laplacian (fun y => χ y*Tv y) x)
  let Lv := fun x => v x*(-Laplacian.laplacian (fun y => χ y*Tu y) x)
  let Fu := fun x => (A x*v x+h₁ x+q x)*(χ x*Tv x)
  let Fv := fun x => (B x*u x+h₂ x+q x)*(χ x*Tu x)
  have he (x : E) : Q x+(Lu x-Fu x)+(Lv x-Fv x) =
      u x*χ x*(Bi x-B x)*Tu x + v x*χ x*(Ai x-A x)*Tv x +
        u x*cutoffCommutator χ Tv x + v x*cutoffCommutator χ Tu x -
        h₁ x*χ x*Tv x-h₂ x*χ x*Tu x := by
    dsimp only [Q,Lu,Lv,Fu,Fv]
    rw [negative_laplacian_cutoff hχ hTv,negative_laplacian_cutoff hχ hTu,hPu,hPv]
    ring
  have hiu : IntegrableOn (fun x => Lu x-Fu x) Ω := hgu.2.1.sub hgu.1
  have hiv : IntegrableOn (fun x => Lv x-Fv x) Ω := hgv.2.1.sub hgv.1
  have hi : IntegrableOn (fun x => Q x+(Lu x-Fu x)+(Lv x-Fv x)) Ω :=
    (hqi.add hiu).add hiv
  have hQi : IntegrableOn Q Ω := hqi
  have hLu : IntegrableOn Lu Ω := hgu.2.1
  have hLv : IntegrableOn Lv Ω := hgv.2.1
  have hFu : IntegrableOn Fu Ω := hgu.1
  have hFv : IntegrableOn Fv Ω := hgv.1
  have heu : (∫ x in Ω,Lu x) = ∫ x in Ω,Fu x := hgu.2.2.symm
  have hev : (∫ x in Ω,Lv x) = ∫ x in Ω,Fv x := hgv.2.2.symm
  refine ⟨hi.congr (ae_of_all _ he),?_⟩
  calc
    _ = ∫ x in Ω, Q x+(Lu x-Fu x)+(Lv x-Fv x) := by
      have hadd : (∫ x in Ω,Q x+(Lu x-Fu x)+(Lv x-Fv x)) =
          (∫ x in Ω,Q x+(Lu x-Fu x))+(∫ x in Ω,Lv x-Fv x) :=
        integral_add (hQi.add hiu) hiv
      have hadd' : (∫ x in Ω,Q x+(Lu x-Fu x)) =
          (∫ x in Ω,Q x)+(∫ x in Ω,Lu x-Fu x) := integral_add hQi hiu
      have hsubu : (∫ x in Ω,Lu x-Fu x) =
          (∫ x in Ω,Lu x)-(∫ x in Ω,Fu x) := integral_sub hLu hFu
      have hsubv : (∫ x in Ω,Lv x-Fv x) =
          (∫ x in Ω,Lv x)-(∫ x in Ω,Fv x) := integral_sub hLv hFv
      rw [hadd,hadd',hsubu,hsubv,heu,hev]
      ring
    _ = _ := integral_congr_ae (ae_of_all _ he)

end RadialPower.ProjectedLinear
