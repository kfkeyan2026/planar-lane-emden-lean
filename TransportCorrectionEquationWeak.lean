import TransportCorrectionEquationCalculus
import TransportCorrectionWeakCommutator
import LinearProjectedPotentialC1
import SignedGreenPoissonAddition

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace RadialPower.TransportCorrection
open Residual Residual.Spatial ProjectedLinear SignedGreen ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary parameter equation and the true weak spatial transport
equation add to the manuscript's augmented sharp equation. The old and
differentiated multiplier coefficients are both retained. -/
theorem nonlinear_correction_transport_weak_equation {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 < p) {B u v R ζ du dv dB ds dR : E → ℝ}
    (Q DQ : ι → E → ℝ) (c dc : ι → ℝ)
    (hB : ContDiffOn ℝ 1 B Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hv : ContDiffOn ℝ 1 v Ω) (hR : ContDiffOn ℝ 1 R Ω)
    (hQ : ∀j,ContDiffOn ℝ 1 (Q j) Ω) (hB0 : ∀x∈Ω,0 ≤ B x)
    (hζ : ContDiff ℝ ∞ ζ) (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ ⊆ Ω)
    (hbase : IsH01Poisson Ω
      (fun x => -R x+((max (B x+v x) 0)^p-(max (B x) 0)^p)+∑j,c j*Q j x) u)
    (hordinary : IsH01Poisson Ω
      (fun x => (p*(max (B x+v x) 0)^(p-1))*(dv x+dB x)+
        ∑j,dc j*Q j x+∑j,c j*DQ j x-ds x) du)
    (hraw : ∀x∈Ω,ds x=dR x+p*(B x)^(p-1)*dB x) (i : Fin 2) :
    let A := fun x => p*(max (B x+v x) 0)^(p-1)
    let A₀ := fun x => p*(B x)^(p-1)
    let g := fun x => dv x+ζ x*classicalPartial v i x
    let H := fun x => (A x-A₀ x)*(dB x+ζ x*classicalPartial B i x)-
      (dR x+ζ x*classicalPartial R i x)-transportCommutator ζ u i x+
      ∑j,c j*(DQ j x+ζ x*classicalPartial (Q j) i x)
    IsH01Poisson Ω (fun x => A x*g x+H x+∑j,dc j*Q j x)
      (fun x => du x+ζ x*classicalPartial u i x) := by
  intro A A₀ g H
  have hF : ContDiffOn ℝ 1
      (fun x => -R x+((max (B x+v x) 0)^p-(max (B x) 0)^p)+∑j,c j*Q j x) Ω :=
    (hR.neg.add (((max_rpow_contDiff_one hp).comp_contDiffOn (hB.add hv)).sub
      ((max_rpow_contDiff_one hp).comp_contDiffOn hB))).add
        (ContDiffOn.sum (fun j _ => contDiffOn_const.mul (hQ j)))
  have hspace := transport_cutoff_isH01Poisson hΩ hb hu hF hbase hζ hcζ hsζ i
  apply isH01Poisson_source_congr hΩ (isH01Poisson_add hΩ hordinary hspace)
  intro x hx
  dsimp only
  rw [correction_source_partial hp Q c (hB.contDiffAt (hΩ.mem_nhds hx))
    (hv.contDiffAt (hΩ.mem_nhds hx)) (hR.contDiffAt (hΩ.mem_nhds hx))
    (fun j => (hQ j).contDiffAt (hΩ.mem_nhds hx)) (hB0 x hx) i,hraw x hx]
  dsimp only [A,A₀,g,H]
  simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  have hsum : (∑j,c j*(ζ x*classicalPartial (Q j) i x))=
      ∑j,ζ x*(c j*classicalPartial (Q j) i x) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

end RadialPower.TransportCorrection
