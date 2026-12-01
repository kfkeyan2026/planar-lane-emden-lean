import ProjectionWeakSecondLocalization
import ProjectionLocalizedGraphH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual W12 regularity of gradient components passes across local equality
of the data by genuine weak-gradient uniqueness and an explicit witness. -/
theorem weakGrad_memW12_localize_eqOn {S T D : Set EuclideanPlane}
    (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D)
    (hv2 : ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) T) :
    ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wu.weakGrad x j) D := by
  intro j
  let wj := (hv2 j).someWitness.restrict hD hDT
  exact (ProjectionWeak.witnessCongrAE wj
    (weakGrad_eq_ae_on_eqOn hD hDS hDT wu wv he j)).memW1p

/-- The actual uncut graph pullback of every original Dirichlet Poisson
solution has genuine H2 regularity on a fixed smaller boundary half-ball.
Neither transformed H2 nor cutoff regularity is an input hypothesis. -/
theorem finite_C4_uniform_uncut_H2 {Ω V : Set EuclideanPlane}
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
      ∃ r > 0, r < R ∧
        ∀ f P : EuclideanPlane → ℝ, Continuous f → ProjectionWeak.IsH01Poisson Ω f P →
          ∃ wu : DeGiorgi.MemW1pWitness 2 (P ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω),
            ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wu.weakGrad x j)
              (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,he,hec,R,hR,hlocal,r,hr,hrR,η,_,_,_,_,hall⟩ :=
    finite_C4_uniform_localized_H2 hΩ hΩb hV hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,he,hec,R,hR,hlocal,r,hr,hrR,?_⟩
  intro f P hf hP
  obtain ⟨hloc,hagree,wv,hv2⟩ := hall f P hf hP
  obtain ⟨_,_,wu,_⟩ := hloc
  refine ⟨wu,?_⟩
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hDS : Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane ⊆ euclideanGraphLift χ ⁻¹' Ω := by
    intro x hx
    exact (hlocal x (Metric.ball_subset_ball hrR.le hx.1)).mpr hx.2
  exact weakGrad_memW12_localize_eqOn (Metric.isOpen_ball.inter hT) hDS
    inter_subset_right wu wv hagree hv2

end RadialPower.ProjectionBoundaryGeometry
