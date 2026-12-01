import LinearSmallSlopeGraphW2Even
import LinearHigherWitnessOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Weak derivative uniqueness transfers higher integrability back to
genuine L2 derivative witnesses of the same original function. -/
theorem secondWitnessAtExponent_of_same_gradient_witness {u : E → ℝ} {Ω : Set E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hd2 : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω)
    (wp : DeGiorgi.MemW1pWitness p u Ω) (he : wp.weakGrad = w.weakGrad)
    (hdp : ∀ i : Fin 2, DeGiorgi.MemW1p p (fun x => wp.weakGrad x i) Ω) :
    SecondWitnessAtExponent p w := by
  have hfirst : WitnessAtExponent p w := ⟨wp.memLp,fun i => by simpa only [he] using wp.weakGrad_component_memLp i⟩
  refine ⟨hfirst,?_⟩
  intro i
  let w2 := (hd2 i).someWitness
  have hdi : DeGiorgi.MemW1p p (fun x => w.weakGrad x i) Ω := by simpa only [he] using hdp i
  let vp := hdi.someWitness
  refine ⟨w2,hfirst.2 i,?_⟩
  intro j
  have hj := (vp.isWeakGrad j).ae_eq hΩ (w2.isWeakGrad j)
    ((vp.weakGrad_component_memLp j).locallyIntegrable hp)
    ((w2.weakGrad_component_memLp j).locallyIntegrable (by norm_num))
  exact (vp.weakGrad_component_memLp j).ae_eq hj

theorem compact_small_slope_graph_secondAtExponent_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {χ : ℝ → ℝ},
      ContDiff ℝ 2 χ → HasCompactSupport χ → (∀ t, |deriv χ t| ≤ η) →
      ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u HP → HasCompactSupport u →
      ∀ w : DeGiorgi.MemW1pWitness 2 u HP,
        MemLp g 2 (volume.restrict HP) → MemLp g (2*n : ℕ) (volume.restrict HP) →
        (∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
          (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
            ∫ x in HP, g x*φ x) → SecondWitnessAtExponent (2*n : ℕ) w := by
  obtain ⟨η,hη,hη1,hb⟩ := compact_small_slope_graph_second_weak_even n hn
  refine ⟨η,hη,hη1,?_⟩
  intro χ hχ hc hχs u g hu huc w hg2 hgp heq
  obtain ⟨wp,he,hdp⟩ := hb hχ hc hχs hu huc w hg2 hgp heq
  exact secondWitnessAtExponent_of_same_gradient_witness
    (Fact.out : (1:ℝ≥0∞) ≤ (2*n : ℕ)) (isOpen_lt continuous_const (by fun_prop))
    w (compact_graph_poisson_H2 hχ hc hu w hg2 heq) wp he hdp

end RadialPower.ProjectedLinear
