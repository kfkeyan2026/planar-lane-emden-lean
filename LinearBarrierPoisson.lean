import SignedGreenBoundedDirichletC1
import ProjectionPoissonAETransfer
import ResidualProjectionPositiveBase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.LinearBarrier
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The torsion function is constructed from the genuine Dirichlet inverse,
then upgraded to the same classical C2 representative for the constant source.
Both its nonnegativity and its uniform finite upper bound are proved. -/
theorem exists_classical_torsion {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃ (w : E→ℝ) (C : ℝ),0<C ∧ ContDiffOn ℝ 2 w (closure Ω) ∧
      IsH01Poisson Ω (fun _=>1) w ∧ EqOn w (fun _=>0) (frontier Ω) ∧
      (∀x∈Ω,-Laplacian.laplacian w x=1) ∧
      ∀x∈closure Ω,0≤w x ∧ w x≤C := by
  obtain ⟨C,hC,hmain⟩ := SignedGreen.bounded_forcing_dirichlet_C1 hΩ hΩb hgraph
  obtain ⟨P,hPc,hP,hPz,hPb,_⟩ := hmain (fun _ : E=>1) aestronglyMeasurable_const
    1 (by norm_num) (Filter.Eventually.of_forall (fun _=>by norm_num))
  obtain ⟨w,hw,ha,hz,hLap⟩ := finite_C4_classical_Dirichlet_solution
    hΩ hΩb hgraph (contDiff_const : ContDiff ℝ 2 (fun _ : E=>(1:ℝ))) hP
  have he : EqOn w P (closure Ω) := continuous_weak_representatives_unique_on_closure
    hΩ hw.continuousOn hPc.continuousOn ha EventuallyEq.rfl
  have hn := Residual.classical_zero_dirichlet_nonneg hΩ hΩb hw hz
    (fun x hx=>by rw [hLap x hx]; norm_num)
  refine ⟨w,C,hC,hw,hP.congr_ae ha.symm,hz,hLap,?_⟩
  intro x hx
  refine ⟨hn x hx,?_⟩
  rw [he hx]
  have hb := hPb x hx
  have hnP : P x≤|P x| := le_abs_self _
  have hd := norm_nonneg (fderivWithin ℝ P (closure Ω) x)
  nlinarith

end RadialPower.LinearBarrier
