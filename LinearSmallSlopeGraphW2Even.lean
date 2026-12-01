import LinearGraphNeumannBootstrap
import LinearGraphOddFixedPoint
import LinearOddH2Restriction
import LinearSecondWeakExponentGeneral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- Genuine boundary higher regularity on a compact small-slope graph.
H2, the tangential zero trace, and the higher Hessian integrability are
all derived from the original variational PDE. The threshold precedes
the graph, the solution and the source. -/
theorem compact_small_slope_graph_second_weak_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {χ : ℝ → ℝ},
      ContDiff ℝ 2 χ → HasCompactSupport χ → (∀ t, |deriv χ t| ≤ η) →
      ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u HP → HasCompactSupport u →
      ∀ w : DeGiorgi.MemW1pWitness 2 u HP,
        MemLp g 2 (volume.restrict HP) → MemLp g (2*n : ℕ) (volume.restrict HP) →
        (∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
          (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
            ∫ x in HP, g x*φ x) →
        ∃ wp : DeGiorgi.MemW1pWitness (2*n : ℕ) u HP,
          wp.weakGrad = w.weakGrad ∧
          ∀ i : Fin 2, DeGiorgi.MemW1p (2*n : ℕ) (fun x => wp.weakGrad x i) HP := by
  obtain ⟨η,hη,hη1,hboot⟩ := graph_small_slope_raw_Lp_bootstrap n hn
  refine ⟨η,hη,hη1,?_⟩
  intro χ hχ hc hχs u g hu huc w hg2 hgp heq
  have ht := compact_graph_poisson_tangential_memH01 hχ hc hu w hg2 heq
  have hd := compact_graph_poisson_H2 hχ hc hu w hg2 heq
  let wd := fun i => (hd i).someWitness
  let wo := oddReflectionWitness hu w
  let wdo := oddH2DerivativeWitnesses hu w ht wd
  let K := tsupport (oddExtension u)
  have hK : IsCompact K := oddExtension_hasCompactSupport huc
  have huo : ∀ x, x ∉ K → oddExtension u x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  let F := compactH2NegativeLaplacian K wo wdo
  have hF := compactH2NegativeLaplacian_memLp K wo wdo hK
  let G := graphOddLowerSource χ g (fun x => w.weakGrad x 1)
  have hG2 : MemLp G 2 volume := graphOddLowerSource_memLp hχ hc hg2 (w.weakGrad_component_memLp 1)
  have hGp : MemLp G (2*n : ℕ) volume :=
    compact_oddH2_lowerSource_memLp n hn hχ hc hu huc w ht wd hgp
  have haC : Continuous (deriv χ) := (show ContDiff ℝ 1 (deriv χ) from hχ.deriv').continuous
  obtain ⟨hm,hh,hb⟩ := hboot (deriv χ) haC hχs
  have hfix : hF.toLp F = hG2.toLp G +
      graphPerturbationLp 1 (by omega) (deriv χ) hm hh (hF.toLp F) :=
    compact_graph_odd_fixedPoint hχ hc hu huc w ht wd hg2 heq hm hh
  have hFp : MemLp F (2*n : ℕ) volume := (hb hm hh F G hF hG2 hGp hfix).1
  obtain ⟨C,_,hH⟩ := compactH2_hessian_even_bound n hn
  obtain ⟨wp,hgrad⟩ := compact_oddH2_even_first n hn hu huc w ht wd
  refine ⟨wp,hgrad,?_⟩
  intro i
  rw [hgrad]
  have wi : DeGiorgi.MemW1pWitness (2*n : ℕ) (fun x => w.weakGrad x i) HP := {
    memLp := by simpa only [hgrad] using wp.weakGrad_component_memLp i
    weakGrad := (wd i).weakGrad
    weakGrad_component_memLp := ?_
    isWeakGrad := (wd i).isWeakGrad }
  · exact wi.memW1p
  intro j
  have hhigher := (hH K wo wdo hK huo hFp i j).1
  exact (memLp_congr_ae (oddH2DerivativeWitnesses_restrict_ae hu w ht wd i j)).mp
    (hhigher.restrict HP)

/-- The preceding genuine weak derivatives assemble into native W2,2n
membership on the half-plane, directly from the original graph PDE. -/
theorem compact_small_slope_graph_memW2_even (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))] :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {χ : ℝ → ℝ},
      ContDiff ℝ 2 χ → HasCompactSupport χ → (∀ t, |deriv χ t| ≤ η) →
      ∀ {u g : E → ℝ}, DeGiorgi.MemH01 u HP → HasCompactSupport u →
      ∀ w : DeGiorgi.MemW1pWitness 2 u HP,
        MemLp g 2 (volume.restrict HP) → MemLp g (2*n : ℕ) (volume.restrict HP) →
        (∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
          (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
            ∫ x in HP, g x*φ x) → MemWkp 2 (2*n : ℕ) u HP := by
  obtain ⟨η,hη,hη1,hηb⟩ := compact_small_slope_graph_second_weak_even n hn
  refine ⟨η,hη,hη1,?_⟩
  intro χ hχ hc hχs u g hu huc w hg2 hgp heq
  obtain ⟨wp,_,hd⟩ := hηb hχ hc hχs hu huc w hg2 hgp heq
  apply MemWkp.of_weakGrad_memWkp (k := 1) (Fact.out : (1:ℝ≥0∞) ≤ (2*n : ℕ))
    (isOpen_lt continuous_const (by fun_prop)) wp
  intro i
  exact MemWkp.one_iff_memW1p.mpr (hd i)

end RadialPower.ProjectedLinear
