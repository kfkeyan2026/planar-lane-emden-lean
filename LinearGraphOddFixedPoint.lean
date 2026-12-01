import LinearGraphPerturbationOperator
import LinearGraphOddLowerSource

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
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual compact H2 derivatives, identified by the physical Hessian
operator, turn their genuine scalar equation into an equality in L2. -/
theorem compactH2_graph_fixedPoint {u : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0)
    (a : ℝ → ℝ) (hm : MemLp (graphOddMixedCoefficient a) ∞ volume)
    (hh : MemLp (graphOddNormalCoefficient a) ∞ volume)
    {G : E → ℝ} (hG : MemLp G 2 volume)
    (heq : ∀ᵐ x ∂volume,
      -((wd 0).weakGrad x 0+(wd 1).weakGrad x 1) = G x +
        graphOddMixedCoefficient a x * (wd 1).weakGrad x 0 +
        graphOddNormalCoefficient a x * (wd 1).weakGrad x 1) :
    let F := compactH2NegativeLaplacian K w wd
    let hF := compactH2NegativeLaplacian_memLp K w wd hK
    hF.toLp F = hG.toLp G + graphPerturbationLp 1 (by omega) a hm hh (hF.toLp F) := by
  dsimp only
  let F := compactH2NegativeLaplacian K w wd
  have hF := compactH2NegativeLaplacian_memLp K w wd hK
  have hN : F =ᵐ[volume] fun x => -((wd 0).weakGrad x 0+(wd 1).weakGrad x 1) := by
    filter_upwards [compactH2Second_ae K w wd hK hu 0 0,
      compactH2Second_ae K w wd hK hu 1 1] with x h00 h11
    simp only [F,compactH2NegativeLaplacian,← h00,← h11]
  apply Lp.ext
  filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp,hN,heq,
    physicalHessianLp_compactH2 K w wd hK hu 1 0,
    physicalHessianLp_compactH2 K w wd hK hu 1 1,
    graphPerturbationLp_coeFn 1 (by omega) a hm hh (hF.toLp F),
    Lp.coeFn_add (hG.toLp G) (graphPerturbationLp 1 (by omega) a hm hh (hF.toLp F))]
    with x hFx hGx hNx heqx h10 h11 hTx hsum
  dsimp only [F] at hNx
  rw [hsum,Pi.add_apply,hFx,hGx,hTx,h10,h11,hNx,heqx]
  ring

/-- The fixed point is satisfied by the original graph Poisson solution
after odd reflection; it is not imposed as a surrogate PDE assumption. -/
theorem compact_graph_odd_fixedPoint {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u g : E → ℝ} (hu : DeGiorgi.MemH01 u HP) (huc : HasCompactSupport u)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (hg : MemLp g 2 (volume.restrict HP))
    (heq : ∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
      (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in HP, g x*φ x)
    (hm : MemLp (graphOddMixedCoefficient (deriv χ)) ∞ volume)
    (hh : MemLp (graphOddNormalCoefficient (deriv χ)) ∞ volume) :
    let K := tsupport (oddExtension u)
    let wo := oddReflectionWitness hu w
    let wdo := oddH2DerivativeWitnesses hu w ht wd
    let F := compactH2NegativeLaplacian K wo wdo
    let hF := compactH2NegativeLaplacian_memLp K wo wdo (oddExtension_hasCompactSupport huc)
    let G := graphOddLowerSource χ g (fun x => w.weakGrad x 1)
    let hG := graphOddLowerSource_memLp hχ hc hg (w.weakGrad_component_memLp 1)
    hF.toLp F = hG.toLp G + graphPerturbationLp 1 (by omega) (deriv χ) hm hh (hF.toLp F) := by
  dsimp only
  apply compactH2_graph_fixedPoint _ _ _ (oddExtension_hasCompactSupport huc)
    (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  exact graph_oddH2_actual_equation hχ hc hu w ht wd hg heq

end RadialPower.ProjectedLinear
