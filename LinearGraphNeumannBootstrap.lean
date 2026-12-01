import LinearNeumannSmallPerturbation
import LinearGraphPerturbationOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (1≤((2*1:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- The true graph perturbation is bounded using its literal odd mixed
 coefficient and squared slope, and the actual physical Hessian maps. -/
theorem graphPerturbationLp_norm_le (n : ℕ) (hn : 1≤n)
    [Fact (1≤((2*n:ℕ):ℝ≥0∞))] (a : ℝ→ℝ)
    (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
    (hh : MemLp (graphOddNormalCoefficient a) ∞ volume)
    {η K : ℝ} (hη : 0≤η) (ha : ∀ t, |a t|≤η)
    (hK : ∀ i j : Fin 2, ‖physicalHessianLp n hn i j‖≤K) :
    ‖graphPerturbationLp n hn a hm hh‖≤(2*η+η^2)*K := by
  have hS := scalarLpMultiplier_norm_le (2*n:ℕ) _ hm
    (by positivity : 0≤2*η)
    (Eventually.of_forall (graphOddMixedCoefficient_bound hη ha))
  have hQ := scalarLpMultiplier_norm_le (2*n:ℕ) _ hh (sq_nonneg η)
    (Eventually.of_forall (graphOddNormalCoefficient_bound hη ha))
  exact neumannPerturbation_norm_le _ _ _ _ hη hS hQ (hK 1 0) (hK 1 1)

/-- For every even exponent, one genuine positive slope threshold is
 selected before the graph, its solution and its source.  Actual Hessian
 bounds and the literal coefficient bounds imply both half contractions. -/
theorem graph_small_slope_half_contractions (n : ℕ) (hn : 1≤n)
    [Fact (1≤((2*n:ℕ):ℝ≥0∞))] :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ ∀ (a : ℝ→ℝ), Continuous a →
      (∀ t, |a t|≤η) →
      MemLp (graphOddMixedCoefficient a) ∞ volume ∧
      MemLp (graphOddNormalCoefficient a) ∞ volume ∧
      ∀ (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
        (hh : MemLp (graphOddNormalCoefficient a) ∞ volume),
        ‖graphPerturbationLp 1 (by omega) a hm hh‖≤1/2 ∧
        ‖graphPerturbationLp n hn a hm hh‖≤1/2 := by
  obtain ⟨K2,hK2,hH2⟩ := physicalHessianLp_uniform_bound 1 (by omega)
  obtain ⟨Kp,hKp,hHp⟩ := physicalHessianLp_uniform_bound n hn
  obtain ⟨η,hη,hη1,hη2,hηp⟩ := neumann_common_slope_threshold hK2.le hKp.le
  refine ⟨η,hη,hη1,?_⟩
  intro a hc ha
  refine ⟨graphOddMixedCoefficient_memLp hc hη.le ha,
    graphOddNormalCoefficient_memLp hc hη.le ha,?_⟩
  intro hm hh
  exact ⟨(graphPerturbationLp_norm_le 1 (by omega) a hm hh hη.le ha hH2).trans hη2,
    (graphPerturbationLp_norm_le n hn a hm hh hη.le ha hHp).trans hηp⟩

/-- Actual small-slope graph bootstrap for the original L2 solution.
 No higher integrability or operator contraction premise is supplied. -/
theorem graph_small_slope_Lp_bootstrap (n : ℕ) (hn : 1≤n)
    [Fact (1≤((2*n:ℕ):ℝ≥0∞))] :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ ∀ (a : ℝ→ℝ), Continuous a →
      (∀ t, |a t|≤η) →
      MemLp (graphOddMixedCoefficient a) ∞ volume ∧
      MemLp (graphOddNormalCoefficient a) ∞ volume ∧
      ∀ (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
        (hh : MemLp (graphOddNormalCoefficient a) ∞ volume)
        (G2 : Lp ℝ 2 (volume : Measure E))
        (Gp : Lp ℝ (2*n:ℕ) (volume : Measure E)),
        (G2:E→ℝ)=ᵐ[volume](Gp:E→ℝ) →
        ∀ (F2 : Lp ℝ 2 (volume : Measure E)),
        F2=G2+graphPerturbationLp 1 (by omega) a hm hh F2 →
        ∃ Fp : Lp ℝ (2*n:ℕ) (volume : Measure E),
          (F2:E→ℝ)=ᵐ[volume](Fp:E→ℝ) ∧
          Fp=Gp+graphPerturbationLp n hn a hm hh Fp ∧
          ‖Fp‖≤2*‖Gp‖ ∧ MemLp (F2:E→ℝ) (2*n:ℕ) volume ∧
          (eLpNorm (F2:E→ℝ) (2*n:ℕ) volume).toReal≤2*‖Gp‖ := by
  obtain ⟨η,hη,hη1,hηa⟩ := graph_small_slope_half_contractions n hn
  refine ⟨η,hη,hη1,?_⟩
  intro a hc ha
  obtain ⟨hm,hh,hb⟩ := hηa a hc ha
  refine ⟨hm,hh,?_⟩
  intro hm' hh' G2 Gp hG F2 hF
  exact compatible_neumann_Lp_bootstrap_half _ _ (hb hm' hh').1 (hb hm' hh').2
    (graphPerturbationLp_compatible n hn a hm' hh') G2 Gp hG F2 hF

/-- Raw-function form: the same original L2 function gains the higher
 integrability, with the actual source seminorm on the right. -/
theorem graph_small_slope_raw_Lp_bootstrap (n : ℕ) (hn : 1≤n)
    [Fact (1≤((2*n:ℕ):ℝ≥0∞))] :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ ∀ (a : ℝ→ℝ), Continuous a →
      (∀ t, |a t|≤η) →
      MemLp (graphOddMixedCoefficient a) ∞ volume ∧
      MemLp (graphOddNormalCoefficient a) ∞ volume ∧
      ∀ (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
        (hh : MemLp (graphOddNormalCoefficient a) ∞ volume)
        (F G : E→ℝ) (hF : MemLp F 2 volume) (hG2 : MemLp G 2 volume)
        (hGp : MemLp G (2*n:ℕ) volume),
        hF.toLp F=hG2.toLp G+graphPerturbationLp 1 (by omega) a hm hh (hF.toLp F) →
        MemLp F (2*n:ℕ) volume ∧
          (eLpNorm F (2*n:ℕ) volume).toReal≤2*(eLpNorm G (2*n:ℕ) volume).toReal := by
  obtain ⟨η,hη,hη1,hηa⟩ := graph_small_slope_Lp_bootstrap n hn
  refine ⟨η,hη,hη1,?_⟩
  intro a hc ha
  obtain ⟨hm,hh,hb⟩ := hηa a hc ha
  refine ⟨hm,hh,?_⟩
  intro hm' hh' F G hF hG2 hGp hfix
  obtain ⟨Fp,he,_,_,hmF,hbF⟩ := hb hm' hh' (hG2.toLp G) (hGp.toLp G)
    (hG2.coeFn_toLp.trans hGp.coeFn_toLp.symm) (hF.toLp F) hfix
  refine ⟨(memLp_congr_ae hF.coeFn_toLp).mp hmF,?_⟩
  simpa only [eLpNorm_congr_ae hF.coeFn_toLp,Lp.norm_toLp] using hbF

end RadialPower.ProjectedLinear
