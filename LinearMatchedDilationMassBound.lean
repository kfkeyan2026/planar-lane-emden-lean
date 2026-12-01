import LinearDilationMultiplierZero
import LinearWeightedFluxError
import LinearBoundaryFluxBound
import LinearDiskMeasure
import ResidualPotentialContinuous
import ResidualProjectionPositiveActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear
open Geometric ProjectionCell Residual
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Quantitative finite-p weighted source mass on the original domain.
The literal translation multipliers cancel by radial oddness and disjoint
support. Only the genuine source and coefficient L1 errors remain. -/
theorem matched_dilation_weighted_mass_bound {Ω : Set Plane} (hΩ : IsOpen Ω)
    {n : ℕ} (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p) (hp2 : 2 < p) (hq2 : 2 < κ*p)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {T R : ℝ} (hcut : ∀r,T ≤ r → χ r=0)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (i : Fin n)
    (hR : 0 < R) (hBall : Metric.closedBall (ξ i) R ⊆ Ω)
    (hdis : ∀j : Fin n,j≠i → Disjoint (Metric.closedBall (ξ i) R) (Metric.ball (ξ j) T))
    (c : Fin n×Fin 2 → ℝ) {u v f g A B h1 h2 : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hpu : ∀x∈Metric.closedBall (ξ i) R,-Laplacian.laplacian u x=f x)
    (hpv : ∀x∈Metric.closedBall (ξ i) R,-Laplacian.laplacian v x=g x)
    (hf : ∀x∈Metric.closedBall (ξ i) R,f x=A x*v x+h1 x+matchedMultiplierSource χ p κ ξ z c x)
    (hg : ∀x∈Metric.closedBall (ξ i) R,g x=B x*u x+h2 x+matchedMultiplierSource χ p κ ξ z c x)
    (hA : ContinuousOn A (Metric.closedBall (ξ i) R))
    (hB : ContinuousOn B (Metric.closedBall (ξ i) R))
    (hh1 : ContinuousOn h1 (Metric.closedBall (ξ i) R))
    (hh2 : ContinuousOn h2 (Metric.closedBall (ξ i) R))
    {C M b D : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hS : ∀x∈Metric.closedBall (ξ i) R,
      |matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i) x|+
      |matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i) x| ≤ C)
    (huv : ∀x∈Metric.closedBall (ξ i) R,|u x|+|v x| ≤ M)
    (hval : ∀θ : ℝ,|u (physicalCircle (ξ i) R θ)|+|v (physicalCircle (ξ i) R θ)| ≤ b)
    (hderiv : ∀θ : ℝ,
      ‖fderiv ℝ (matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)) (physicalCircle (ξ i) R θ)‖+
      ‖fderiv ℝ (matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)) (physicalCircle (ξ i) R θ)‖ ≤ D) :
    let Su := matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
    let Sv := matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
    let A0 := fun x => p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)
    let B0 := fun x => (κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)
    |Sv (physicalCircle (ξ i) R 0)*(∫x in Metric.ball (ξ i) R,f x)+
      Su (physicalCircle (ξ i) R 0)*(∫x in Metric.ball (ξ i) R,g x)| ≤
    C*((∫x in Metric.ball (ξ i) R,|h1 x|+|h2 x|)+
      M*(∫x in Metric.ball (ξ i) R,|A x-A0 x|+|B x-B0 x|))+(2*Real.pi)*R*b*D := by
  let Su := matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
  let Sv := matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
  let A0 := fun x => p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)
  let B0 := fun x => (κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)
  let K := matchedMultiplierSource χ p κ ξ z c
  let F := fun x => Sv x*h1 x+Su x*h2 x+(A x-A0 x)*Sv x*v x+(B x-B0 x)*Su x*u x
  have hSC := actual_matched_dilation_equations p κ hp hq hp2 hq2 ξ z i
  have hSu : ContinuousOn Su (Metric.closedBall (ξ i) R) := hSC.1.continuous.continuousOn
  have hSv : ContinuousOn Sv (Metric.closedBall (ξ i) R) := hSC.2.1.continuous.continuousOn
  obtain ⟨hCellU,hCellV⟩ := matched_cells_contDiff_two p κ hp hq ξ z i
  have hA0 : Continuous A0 :=
    ((hCellV.continuous.max continuous_const).rpow_const (fun _ => Or.inr (by linarith))).const_mul p
  have hB0 : Continuous B0 :=
    ((hCellU.continuous.max continuous_const).rpow_const (fun _ => Or.inr (by linarith))).const_mul (κ*p)
  have huc := hu.continuousOn.mono hBall
  have hvc := hv.continuousOn.mono hBall
  have hFC : ContinuousOn F (Metric.closedBall (ξ i) R) :=
    (((hSv.mul hh1).add (hSu.mul hh2)).add (((hA.sub hA0.continuousOn).mul hSv).mul hvc)).add
      (((hB.sub hB0.continuousOn).mul hSu).mul huc)
  have hhI : IntegrableOn (fun x => |h1 x|+|h2 x|) (Metric.closedBall (ξ i) R) :=
    (hh1.abs.add hh2.abs).integrableOn_compact (isCompact_closedBall (ξ i) R)
  have hDI : IntegrableOn (fun x => |A x-A0 x|+|B x-B0 x|) (Metric.closedBall (ξ i) R) :=
    ((hA.sub hA0.continuousOn).abs.add (hB.sub hB0.continuousOn).abs).integrableOn_compact
    (isCompact_closedBall (ξ i) R)
  have hSAE : ∀ᵐ x ∂volume.restrict (Metric.closedBall (ξ i) R),|Su x|+|Sv x| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact hS x hx
  have huvAE : ∀ᵐ x ∂volume.restrict (Metric.closedBall (ξ i) R),|u x|+|v x| ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact huv x hx
  obtain ⟨hFI,hFB⟩ := weighted_flux_error_integrable_bound hC hSAE huvAE hhI hDI
    (hFC.aestronglyMeasurable measurableSet_closedBall)
  have hKI := matched_dilation_all_multiplier_zero p κ hp hq hp2 hq2 hχ hcut ξ z i hdis c
  have hEq := matched_dilation_weighted_mass_identity hΩ p κ hp hq hp2 hq2 ξ z i hR hBall hu hv hpu hpv
    (h1:=fun x => h1 x+K x) (h2:=fun x => h2 x+K x)
    (fun x hx => by rw [hf x hx]; dsimp only [K]; ring)
    (fun x hx => by rw [hg x hx]; dsimp only [K]; ring)
  dsimp only at hEq
  have hE : (∫x in Metric.closedBall (ξ i) R,
      Sv x*(h1 x+K x)+Su x*(h2 x+K x)+(A x-A0 x)*Sv x*v x+(B x-B0 x)*Su x*u x)=
      ∫x in Metric.closedBall (ξ i) R,F x := by
    calc
      _ = ∫x in Metric.closedBall (ξ i) R,F x+K x*Su x+K x*Sv x := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [F]
        ring
      _ = _ := by
        rw [integral_add (f:=fun x => F x+K x*Su x) (g:=fun x => K x*Sv x)
          (hFI.add hKI.1) hKI.2.1,
          integral_add (f:=F) (g:=fun x => K x*Su x) hFI hKI.1,hKI.2.2.1,hKI.2.2.2]
        ring
  change _ = ∫x in Metric.closedBall (ξ i) R,
    Sv x*(h1 x+K x)+Su x*(h2 x+K x)+(A x-A0 x)*Sv x*v x+(B x-B0 x)*Su x*u x at hEq
  rw [hE] at hEq
  have hBoundary := physical_boundary_pair_estimate hR.le hb hD hval hderiv
  have htriangle := abs_sub_le (∫x in Metric.closedBall (ξ i) R,F x) 0
    (∫θ in -Real.pi..Real.pi,R*(u (physicalCircle (ξ i) R θ)*
      fderiv ℝ Sv (physicalCircle (ξ i) R θ) (physicalNormal θ)+
      v (physicalCircle (ξ i) R θ)*fderiv ℝ Su (physicalCircle (ξ i) R θ) (physicalNormal θ)))
  simp only [sub_zero,zero_sub,abs_neg] at htriangle
  have hresult := htriangle.trans (add_le_add hFB hBoundary)
  rw [←hEq,add_sub_cancel_right] at hresult
  simpa only [physical_ball_restrict_eq] using hresult

end RadialPower.ProjectedLinear
