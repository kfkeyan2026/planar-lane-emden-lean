import DiskDirichletLocalProfile

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

def DiskProfile.normalizationScale {p q : ℝ} (sol : DiskProfile p q) : ℝ :=
  (sol.v 0)^(-1/scalingBeta p q)

def DiskProfile.normalizationParameter {p q : ℝ} (sol : DiskProfile p q) : ℝ :=
  sol.normalizationScale^(scalingAlpha p q)*sol.u 0

theorem DiskProfile.normalization_spec {p q : ℝ} (sol : DiskProfile p q)
    (hp : 1 < p) (hq : 1 < q) :
    0 < sol.normalizationScale ∧ 0 < sol.normalizationParameter ∧
      sol.normalizationScale^(scalingBeta p q)*sol.v 0=1 := by
  have hv : 0 < sol.v 0 := sol.positive_v 0 ⟨le_rfl,zero_lt_one⟩
  have hu : 0 < sol.u 0 := sol.positive_u 0 ⟨le_rfl,zero_lt_one⟩
  have hb := (scaling_exponents hp hq).2.1
  have ht : 0 < sol.normalizationScale := Real.rpow_pos_of_pos hv _
  refine ⟨ht,mul_pos (Real.rpow_pos_of_pos ht _) hu,?_⟩
  dsimp [DiskProfile.normalizationScale]
  rw [←Real.rpow_mul hv.le,div_mul_cancel₀ _ hb.ne',Real.rpow_neg_one,inv_mul_cancel₀ hv.ne']

theorem DiskProfile.normalized_local_equations {p q R : ℝ} (sol : DiskProfile p q)
    (hp : 1 < p) (hq : 1 < q) (hR : sol.normalizationScale*R < 1) :
    LocalEquation R
      (fun r => sol.normalizationScale^(scalingAlpha p q)*sol.u (sol.normalizationScale*r))
      (fun r => sol.normalizationScale^(scalingAlpha p q)*sol.normalizationScale*deriv sol.u (sol.normalizationScale*r))
      (fun r => -positivePower p (sol.normalizationScale^(scalingBeta p q)*sol.v (sol.normalizationScale*r))) ∧
    LocalEquation R
      (fun r => sol.normalizationScale^(scalingBeta p q)*sol.v (sol.normalizationScale*r))
      (fun r => sol.normalizationScale^(scalingBeta p q)*sol.normalizationScale*deriv sol.v (sol.normalizationScale*r))
      (fun r => -positivePower q (sol.normalizationScale^(scalingAlpha p q)*sol.u (sol.normalizationScale*r))) := by
  have ht := (sol.normalization_spec hp hq).1
  have hb := scaling_power_balances hp hq ht
  have hloc := sol.local_equations (lt_trans zero_lt_one hp) (lt_trans zero_lt_one hq) hR
  constructor
  · apply (hloc.1.scale (sol.normalizationScale^(scalingAlpha p q)) ht).congr_source
    intro r _
    rw [positivePower_mul (Real.rpow_pos_of_pos ht _).le,hb.1]
    ring
  · apply (hloc.2.scale (sol.normalizationScale^(scalingBeta p q)) ht).congr_source
    intro r _
    rw [positivePower_mul (Real.rpow_pos_of_pos ht _).le,hb.2]
    ring

/-- A candidate disk solution is identified with the constructed global
shooting solution only inside its normalized disk. -/
theorem DiskProfile.normalized_matches {p q : ℝ} (sol : DiskProfile p q)
    (family : ∀ s, Solution p q s) (hp : 1 < p) (hq : 1 < q)
    {r : ℝ} (hr : r ∈ Ico 0 (1/sol.normalizationScale)) :
    (family sol.normalizationParameter).u r=
      sol.normalizationScale^(scalingAlpha p q)*sol.u (sol.normalizationScale*r) ∧
    (family sol.normalizationParameter).v r=
      sol.normalizationScale^(scalingBeta p q)*sol.v (sol.normalizationScale*r) := by
  have ht := (sol.normalization_spec hp hq).1
  have htr : sol.normalizationScale*r < 1 := by
    have hh := (lt_div_iff₀ ht).mp hr.2
    nlinarith
  have hloc := sol.normalized_local_equations hp hq htr
  apply local_power_uniqueness hp hq hr.1
    (regular_local (family sol.normalizationParameter).equation_u r)
    (regular_local (family sol.normalizationParameter).equation_v r) hloc.1 hloc.2
    ?_ ?_ r ⟨hr.1,le_rfl⟩
  · rw [(family sol.normalizationParameter).initial_u,mul_zero]
    rfl
  · rw [(family sol.normalizationParameter).initial_v,mul_zero]
    exact (sol.normalization_spec hp hq).2.2.symm

theorem interval_endpoint_eq {f g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (heq : ∀ r ∈ Ico 0 R, f r=g r) : f R=g R := by
  have hclosed := isClosed_Icc.isClosed_eq hf hg
  have hh : closure (Ico 0 R) ⊆ {r ∈ Icc 0 R | f r=g r} :=
    closure_minimal (fun r hr => ⟨⟨hr.1,hr.2.le⟩,heq r hr⟩) hclosed
  rw [closure_Ico hR.ne] at hh
  exact (hh ⟨hR.le,le_rfl⟩).2

theorem DiskProfile.normalized_common_zero {p q : ℝ} (sol : DiskProfile p q)
    (family : ∀ s, Solution p q s) (hp : 1 < p) (hq : 1 < q) :
    (family sol.normalizationParameter).u (1/sol.normalizationScale)=0 ∧
    (family sol.normalizationParameter).v (1/sol.normalizationScale)=0 := by
  have ht := (sol.normalization_spec hp hq).1
  have hT : 0 < 1/sol.normalizationScale := one_div_pos.mpr ht
  have hm : MapsTo (fun r => sol.normalizationScale*r)
      (Icc 0 (1/sol.normalizationScale)) (Icc 0 1) := by
    intro r hr
    refine ⟨mul_nonneg ht.le hr.1,?_⟩
    have hh := mul_le_mul_of_nonneg_left hr.2 ht.le
    simpa only [mul_one_div_cancel ht.ne'] using hh
  have hcu : ContinuousOn (fun r => sol.normalizationScale^(scalingAlpha p q)*sol.u (sol.normalizationScale*r))
      (Icc 0 (1/sol.normalizationScale)) :=
    continuousOn_const.mul (sol.continuous_u.comp (continuousOn_const.mul continuousOn_id) hm)
  have hcv : ContinuousOn (fun r => sol.normalizationScale^(scalingBeta p q)*sol.v (sol.normalizationScale*r))
      (Icc 0 (1/sol.normalizationScale)) :=
    continuousOn_const.mul (sol.continuous_v.comp (continuousOn_const.mul continuousOn_id) hm)
  have hu := interval_endpoint_eq hT
    ((family sol.normalizationParameter).equation_u.continuous.mono (fun _ hr => hr.1)) hcu
    (fun r hr => (sol.normalized_matches family hp hq hr).1)
  have hv := interval_endpoint_eq hT
    ((family sol.normalizationParameter).equation_v.continuous.mono (fun _ hr => hr.1)) hcv
    (fun r hr => (sol.normalized_matches family hp hq hr).2)
  simpa only [mul_one_div_cancel ht.ne',sol.boundary_u,sol.boundary_v,mul_zero] using And.intro hu hv

end DiskRadialFamily
#print axioms DiskRadialFamily.DiskProfile.normalization_spec
#print axioms DiskRadialFamily.DiskProfile.normalized_matches
#print axioms DiskRadialFamily.DiskProfile.normalized_common_zero
