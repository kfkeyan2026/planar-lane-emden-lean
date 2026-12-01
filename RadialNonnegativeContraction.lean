import RadialNonlinearContraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialNonnegative

/-- Genuine nonnegative globally Lipschitz nonlinear sources. -/
structure SourceData where
  F : ℝ → ℝ
  G : ℝ → ℝ
  continuousF : Continuous F
  continuousG : Continuous G
  nonnegF : ∀ x, 0 ≤ F x
  nonnegG : ∀ x, 0 ≤ G x
  L : ℝ
  nonnegL : 0 ≤ L
  lipschitzF : ∀ x y, |F x-F y| ≤ L*|x-y|
  lipschitzG : ∀ x y, |G x-G y| ≤ L*|x-y|

def sourceU (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    (z : WeightedPair R) (r : ℝ) : ℝ := -D.F (weightedV hR lam z r)
def sourceV (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    (z : WeightedPair R) (r : ℝ) : ℝ := -D.G (weightedU hR lam z r)

theorem sourceU_continuous (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    (z : WeightedPair R) : Continuous (sourceU D hR lam z) :=
  (D.continuousF.comp (weightedV_continuous hR lam z)).neg
theorem sourceV_continuous (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    (z : WeightedPair R) : Continuous (sourceV D hR lam z) :=
  (D.continuousG.comp (weightedU_continuous hR lam z)).neg

theorem source_difference (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    (z y : WeightedPair R) (t : ℝ) :
    |sourceU D hR lam z t-sourceU D hR lam y t| ≤ D.L*Real.exp (lam*t)*‖z-y‖ ∧
    |sourceV D hR lam z t-sourceV D hR lam y t| ≤ D.L*Real.exp (lam*t)*‖z-y‖ := by
  have hw := weighted_pair_difference hR lam z y t
  constructor
  · dsimp [sourceU]
    rw [neg_sub_neg,abs_sub_comm]
    exact (D.lipschitzF _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hw.2 D.nonnegL])
  · dsimp [sourceV]
    rw [neg_sub_neg,abs_sub_comm]
    exact (D.lipschitzG _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hw.1 D.nonnegL])

def weightedMap (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (s lam : ℝ)
    (z : WeightedPair R) : WeightedPair R :=
  ⟨fun r => Real.exp (-lam*(r:ℝ)) •
    (s+evenPotential (sourceU D hR lam z) r,evenPotential (sourceV D hR lam z) r), by
    have hu := (regularEquation_evenPotential (sourceU_continuous D hR lam z).continuousOn).continuous
    have hv := (regularEquation_evenPotential (sourceV_continuous D hR lam z).continuousOn).continuous
    apply (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
    apply Continuous.prodMk
    · exact continuous_const.add (hu.comp_continuous continuous_subtype_val (fun r => r.property.1))
    · exact hv.comp_continuous continuous_subtype_val (fun r => r.property.1)⟩

theorem weightedMap_contracting (D : SourceData) {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    ContractingWith (1/2) (weightedMap D hR s (2*R*D.L+1)) := by
  let lam := 2*R*D.L+1
  have hlam : 0 < lam := by dsimp [lam]; nlinarith [mul_nonneg hR D.nonnegL]
  have hratio : R*D.L/lam ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ hlam).mpr
    dsimp [lam]
    linarith
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun z y => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  change ‖weightedMap D hR s lam z-weightedMap D hR s lam y‖ ≤ (1/2:ℝ)*‖z-y‖
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro r
  have hU := weighted_potential_difference
    (sourceU_continuous D hR lam z).continuousOn (sourceU_continuous D hR lam y).continuousOn
    r.property hlam D.nonnegL (norm_nonneg (z-y)) (fun t _ => (source_difference D hR lam z y t).1)
  have hV := weighted_potential_difference
    (sourceV_continuous D hR lam z).continuousOn (sourceV_continuous D hR lam y).continuousOn
    r.property hlam D.nonnegL (norm_nonneg (z-y)) (fun t _ => (source_difference D hR lam z y t).2)
  have hU' := hU.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  have hV' := hV.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  change ‖Real.exp (-lam*(r:ℝ)) •
      ((s+evenPotential (sourceU D hR lam z) r,evenPotential (sourceV D hR lam z) r) : ℝ × ℝ) -
      Real.exp (-lam*(r:ℝ)) •
      ((s+evenPotential (sourceU D hR lam y) r,evenPotential (sourceV D hR lam y) r) : ℝ × ℝ)‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,add_sub_add_left_eq_sub]
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le hU' hV'

end RadialNonnegative

#print axioms RadialNonnegative.sourceU_continuous
#print axioms RadialNonnegative.sourceV_continuous
#print axioms RadialNonnegative.source_difference
#print axioms RadialNonnegative.weightedMap_contracting
