import RadialWeightedVolterra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

abbrev RadialInterval (R : ℝ) := Icc (0:ℝ) R
abbrev WeightedPair (R : ℝ) := C(RadialInterval R, ℝ × ℝ)

def weightedU {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) (z : WeightedPair R) (r : ℝ) : ℝ :=
  Real.exp (lam*r)*(z (projIcc 0 R hR r)).1

def weightedV {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) (z : WeightedPair R) (r : ℝ) : ℝ :=
  Real.exp (lam*r)*(z (projIcc 0 R hR r)).2

lemma weightedU_continuous {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) (z : WeightedPair R) :
    Continuous (weightedU hR lam z) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((z.continuous.comp continuous_projIcc).fst)

lemma weightedV_continuous {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) (z : WeightedPair R) :
    Continuous (weightedV hR lam z) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((z.continuous.comp continuous_projIcc).snd)

def clippedSourceU {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) (z : WeightedPair R) (r : ℝ) : ℝ :=
  -Real.exp (min (weightedV hR lam z r) 0)

def clippedSourceV {R : ℝ} (hR : 0 ≤ R) (s lam : ℝ) (z : WeightedPair R) (r : ℝ) : ℝ :=
  -Real.exp (min (weightedU hR lam z r) s)

lemma clippedSourceU_continuous {R : ℝ} (hR : 0 ≤ R) (lam : ℝ) (z : WeightedPair R) :
    Continuous (clippedSourceU hR lam z) :=
  (Real.continuous_exp.comp ((weightedV_continuous hR lam z).min continuous_const)).neg

lemma clippedSourceV_continuous {R : ℝ} (hR : 0 ≤ R) (s lam : ℝ) (z : WeightedPair R) :
    Continuous (clippedSourceV hR s lam z) :=
  (Real.continuous_exp.comp ((weightedU_continuous hR lam z).min continuous_const)).neg

lemma weighted_pair_difference {R : ℝ} (hR : 0 ≤ R) (lam : ℝ)
    (z y : WeightedPair R) (t : ℝ) :
    |weightedU hR lam z t-weightedU hR lam y t| ≤ Real.exp (lam*t)*‖z-y‖ ∧
    |weightedV hR lam z t-weightedV hR lam y t| ≤ Real.exp (lam*t)*‖z-y‖ := by
  have hb := (z-y).norm_coe_le_norm (projIcc 0 R hR t)
  have hu := (norm_fst_le ((z-y) (projIcc 0 R hR t))).trans hb
  have hv := (norm_snd_le ((z-y) (projIcc 0 R hR t))).trans hb
  simp only [ContinuousMap.sub_apply,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at hu hv
  constructor
  · dsimp [weightedU]
    rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  · dsimp [weightedV]
    rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

lemma clipped_source_difference {R : ℝ} (hR : 0 ≤ R) (s lam : ℝ)
    (z y : WeightedPair R) (t : ℝ) :
    |clippedSourceU hR lam z t-clippedSourceU hR lam y t| ≤
      (1+Real.exp s)*Real.exp (lam*t)*‖z-y‖ ∧
    |clippedSourceV hR s lam z t-clippedSourceV hR s lam y t| ≤
      (1+Real.exp s)*Real.exp (lam*t)*‖z-y‖ := by
  have hw := weighted_pair_difference hR lam z y t
  have hu := exp_min_lipschitz 0 (weightedV hR lam z t) (weightedV hR lam y t)
  have hv := exp_min_lipschitz s (weightedU hR lam z t) (weightedU hR lam y t)
  rw [Real.exp_zero,one_mul] at hu
  have hbU := hu.trans hw.2
  have hbV := hv.trans (mul_le_mul_of_nonneg_left hw.1 (Real.exp_pos s).le)
  have hnon : 0 ≤ Real.exp (lam*t)*‖z-y‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  constructor
  · dsimp [clippedSourceU]
    rw [neg_sub_neg,abs_sub_comm]
    nlinarith [mul_nonneg (Real.exp_pos s).le hnon]
  · dsimp [clippedSourceV]
    rw [neg_sub_neg,abs_sub_comm]
    nlinarith

def nonlinearWeightedMap {R : ℝ} (hR : 0 ≤ R) (s lam : ℝ)
    (z : WeightedPair R) : WeightedPair R :=
  ⟨fun r => Real.exp (-lam*(r:ℝ)) •
    (s+evenPotential (clippedSourceU hR lam z) r,
      evenPotential (clippedSourceV hR s lam z) r), by
    have hu := (regularEquation_evenPotential (clippedSourceU_continuous hR lam z).continuousOn).continuous
    have hv := (regularEquation_evenPotential (clippedSourceV_continuous hR s lam z).continuousOn).continuous
    apply (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
    apply Continuous.prodMk
    · exact continuous_const.add (hu.comp_continuous continuous_subtype_val (fun r => r.property.1))
    · exact hv.comp_continuous continuous_subtype_val (fun r => r.property.1)⟩

theorem nonlinearWeightedMap_contracting {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    ContractingWith (1/2) (nonlinearWeightedMap hR s (2*R*(1+Real.exp s)+1)) := by
  let lam := 2*R*(1+Real.exp s)+1
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hL : 0 ≤ 1+Real.exp s := by positivity
  have hratio : R*(1+Real.exp s)/lam ≤ (1:ℝ)/2 := by
    apply (div_le_iff₀ hlam).mpr
    dsimp [lam]
    linarith
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun z y => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  change ‖nonlinearWeightedMap hR s lam z-nonlinearWeightedMap hR s lam y‖ ≤
    (1/2:ℝ)*‖z-y‖
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro r
  have hU := weighted_potential_difference
    (clippedSourceU_continuous hR lam z).continuousOn
    (clippedSourceU_continuous hR lam y).continuousOn r.property hlam hL (norm_nonneg (z-y))
    (fun t _ => (clipped_source_difference hR s lam z y t).1)
  have hV := weighted_potential_difference
    (clippedSourceV_continuous hR s lam z).continuousOn
    (clippedSourceV_continuous hR s lam y).continuousOn r.property hlam hL (norm_nonneg (z-y))
    (fun t _ => (clipped_source_difference hR s lam z y t).2)
  have hU' := hU.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  have hV' := hV.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  change ‖Real.exp (-lam*(r:ℝ)) •
      ((s+evenPotential (clippedSourceU hR lam z) r,
        evenPotential (clippedSourceV hR s lam z) r) : ℝ × ℝ) -
      Real.exp (-lam*(r:ℝ)) •
      ((s+evenPotential (clippedSourceU hR lam y) r,
        evenPotential (clippedSourceV hR s lam y) r) : ℝ × ℝ)‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,add_sub_add_left_eq_sub]
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le hU' hV'

end RadialShooting

#print axioms RadialShooting.nonlinearWeightedMap_contracting
