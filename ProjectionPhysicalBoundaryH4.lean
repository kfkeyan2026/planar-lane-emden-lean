import ProjectionFiniteBoundaryH4
import ProjectionPhysicalSourceSmooth
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Literal finite-power physical projections exist and have local H4 at a
finite-C4 boundary. The same chart and cutoff work for every physical datum;
neither a projection nor a Sobolev forcing certificate is an input. -/
theorem actual_physical_uniform_boundary_H4 {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V, y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ s > 0, Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ∀ {p q σ : ℝ} (a : PowerSolution p q σ), 2 < p → 2 < q →
        ∀ (L : ℝ) (ξ : EuclideanPlane),
          let U := fun x : EuclideanPlane => (ProjectionCell.amplitudeU p q L/q)*
            (q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))
          let Vc := fun x : EuclideanPlane => (ProjectionCell.amplitudeV p q L/p)*
            (p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))
          ∃ PU PV : EuclideanPlane → ℝ,
            ProjectionWeak.IsH01Poisson Ω (fun x => (max (Vc x) 0)^p) PU ∧
            ProjectionWeak.IsH01Poisson Ω (fun x => (max (U x) 0)^q) PV ∧
            ∀ P ∈ ({PU,PV} : Set (EuclideanPlane → ℝ)),
              EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
                  (P ∘ euclideanGraphLift χ) x) (P ∘ euclideanGraphLift χ)
                (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) ∧
              ∃ wv : DeGiorgi.MemW1pWitness 2
                (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
                (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
                ∀ j : Fin 2, ∀ wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane,
                  ∀ k : Fin 2, MemW2 (fun x => wj.weakGrad x k) HalfPlane := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ :=
    finite_C4_uniform_localized_H4 hΩ hΩb hV hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,?_⟩
  intro p q σ a hp hq L ξ
  dsimp only
  obtain ⟨hfu,hfv⟩ := ProjectionCell.actual_defined_physical_sources_C2 a hp hq L ξ
  obtain ⟨PU,PV,hPU,hPV,_,_⟩ := ProjectionWeak.actual_physical_cells_variational_projection
    hΩ hΩb a (by linarith : 1 < p) (by linarith : 1 < q) L ξ
  have hU := hall _ PU hfu hPU
  have hV := hall _ PV hfv hPV
  refine ⟨PU,PV,hPU,hPV,?_⟩
  intro P hP
  rcases Set.mem_insert_iff.mp hP with rfl | hP
  · exact hU.2
  · rcases Set.mem_singleton_iff.mp hP with rfl
    exact hV.2

end RadialPower.ProjectionBoundaryGeometry
