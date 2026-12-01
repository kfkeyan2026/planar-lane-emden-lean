import SignedGreenDomainChart
import Mathlib.Topology.MetricSpace.Equicontinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine common C1 derivative bound gives equicontinuity on the actual
closed C4 domain, including the curved boundary; no convexity of the domain
or globally defined differentiable extension of the family is required. -/
theorem closed_domain_C1_equicontinuous {I : Type*} {Ω : Set E}
    (hΩ : IsOpen Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (f : I → E → ℝ) (hf : ∀i,ContDiffOn ℝ 1 (f i) (closure Ω))
    {M : ℝ} (hb : ∀i x,x∈closure Ω → ‖fderivWithin ℝ (f i) (closure Ω) x‖≤M) :
    Equicontinuous (fun i (x : closure Ω)=>f i x) := by
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  obtain ⟨T,S,hT,_hTi,hSc,hSv,_hSu,hxS,hsub,hneigh⟩ :=
    closed_domain_compact_convex_chart hΩ hgraph x.property isOpen_univ (mem_univ _)
  obtain ⟨B,hB⟩ := hSc.exists_bound_of_continuousOn
    (hT.continuous_fderiv one_ne_zero).continuousOn
  let C := (|M|+1)*(|B|+1)
  have hC : 0<C := by dsimp [C]; positivity
  have hmap : MapsTo T S (closure Ω) := fun z hz=>(hsub ⟨z,hz,rfl⟩).1
  have himap : MapsTo T.symm (T '' S) S := by
    rintro y ⟨z,hz,rfl⟩
    simpa using hz
  have hder (i : I) (z : E) (hz : z∈S) :
      HasFDerivWithinAt (fun y=>f i (T y))
        ((fderivWithin ℝ (f i) (closure Ω) (T z)).comp (fderiv ℝ T z)) S z :=
    ((hf i).differentiableOn (by norm_num) (T z) (hmap hz)).hasFDerivWithinAt.comp z
      (hT.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt hmap
  have hbound (i : I) (z : E) (hz : z∈S) :
      ‖(fderivWithin ℝ (f i) (closure Ω) (T z)).comp (fderiv ℝ T z)‖≤C := by
    calc
      _ ≤ ‖fderivWithin ℝ (f i) (closure Ω) (T z)‖*‖fderiv ℝ T z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (|M|+1)*(|B|+1) := mul_le_mul
        ((hb i (T z) (hmap hz)).trans ((le_abs_self M).trans (by linarith)))
        ((hB z hz).trans ((le_abs_self B).trans (by linarith)))
        (norm_nonneg _) (by positivity)
      _ = C := rfl
  obtain ⟨U,hU,hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hneigh
  have hUevent : ∀ᶠy : closure Ω in 𝓝 x,(y:E)∈U :=
    continuous_subtype_val.continuousAt hU
  have hclose : ∀ᶠy : closure Ω in 𝓝 x,
      T.symm (y:E)∈ball (T.symm (x:E)) (ε/C) :=
    (T.symm.continuous.comp continuous_subtype_val).continuousAt
      (ball_mem_nhds _ (div_pos hε hC))
  filter_upwards [hUevent,hclose] with y hyU hyclose
  intro i
  have hyS : (y:E)∈T '' S := hUS ⟨hyU,y.property⟩
  have hv := hSv.norm_image_sub_le_of_norm_hasFDerivWithin_le (hder i) (hbound i)
    (himap hxS) (himap hyS)
  simp only [T.apply_symm_apply] at hv
  have hdist : ‖T.symm (y:E)-T.symm (x:E)‖<ε/C := by
    simpa only [mem_ball,dist_eq_norm] using hyclose
  rw [dist_comm,dist_eq_norm]
  exact hv.trans_lt ((mul_lt_mul_of_pos_left hdist hC).trans_eq (mul_div_cancel₀ ε hC.ne'))

end RadialPower.ProjectedLinear
