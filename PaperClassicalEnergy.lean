import PaperLevelTest
import PdeEnergyClassicalEnergy

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory PlanarPDE DifferentialGeometry.Analysis
open RadialPower.ProjectionWeak RadialPower.Residual.Spatial
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace PlanarArxiv.LevelTest

private theorem grad_cont {D : Domain} {u : PlanarPDE.Plane→ℝ} (hu : ContDiffOn ℝ 2 u D.region) :
    ContinuousOn (DeGiorgi.smoothGradField u) D.region := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (classicalPartial_contDiffOn D.isOpen hu i).continuousOn

theorem compact_green {D : Domain} {u φ : PlanarPDE.Plane→ℝ} (hu : ContDiffOn ℝ 2 u D.region)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D.region) :
    IntegrableOn (fun x=>⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField φ x⟫_ℝ) D.region ∧
    (∫ x in D.region, ⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
      ∫ x in D.region, (-Laplacian.laplacian u x)*φ x := by
  let e (i : Fin 2) := EuclideanSpace.single i (1:ℝ)
  let F (i : Fin 2) := classicalPartial u i
  let V (i : Fin 2) := fun x=>fderiv ℝ φ x (e i)
  have hF i : ContDiffOn ℝ 1 (F i) D.region := classicalPartial_contDiffOn D.isOpen hu i
  have hV i : Continuous (V i) := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hL i : IntegrableOn (fun x=>F i x*V i x) D.region :=
    (((hF i).continuousOn.mul (hV i).continuousOn).continuous_of_tsupport_subset D.isOpen
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (e i)).trans hs))
      ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (e i)).mul_left |>.integrableOn
  have hR i : IntegrableOn (fun x=>fderiv ℝ (F i) x (e i)*φ x) D.region :=
    ((((hF i).continuousOn_fderiv_of_isOpen D.isOpen le_rfl).clm_apply continuousOn_const
      ).mul hφ.continuous.continuousOn |>.continuous_of_tsupport_subset D.isOpen
        (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left |>.integrableOn
  have hparts i := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    (μ:=volume) D.isOpen (hF i) hφ hc hs (e i)
  have hinner (x : PlanarPDE.Plane) : ⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField φ x⟫_ℝ =
      ∑ i, F i x*V i x := by
    simp [DeGiorgi.smoothGradField,PiLp.inner_apply,RCLike.inner_apply,F,V,e,classicalPartial,mul_comm]
  simp_rw [hinner]
  refine ⟨integrable_finsetSum _ (fun i _=>hL i),?_⟩
  rw [integral_finsetSum _ (fun i _=>hL i)]
  simp_rw [show ∀ i, (∫ x in D.region,F i x*V i x) =
    -(∫ x in D.region,fderiv ℝ (F i) x (e i)*φ x) from hparts]
  rw [Finset.sum_neg_distrib,←integral_finsetSum _ (fun i _=>hR i),←integral_neg]
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [laplacian_eq_coordinate_sum ((hu x hx).contDiffAt (D.isOpen.mem_nhds hx))]
  simp [F,e]
  unfold classicalPartial
  ring

private theorem level_identity (D : Domain) {u v f : PlanarPDE.Plane→ℝ} (n : ℕ)
    (hu : ContDiffOn ℝ 2 u D.region) (hv : ContDiffOn ℝ 2 v D.region)
    (hvc : ContinuousOn v (closure D.region)) (hvz : EqOn v 0 (frontier D.region))
    (hvp : ∀ x∈D.region, 0<v x) (hΔ : ∀x∈D.region, -Laplacian.laplacian u x=f x) :
    let Q := fun x=>slope n (v x)*⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField v x⟫_ℝ
    IntegrableOn Q D.region ∧ (∫ x in D.region,Q x)=∫ x in D.region,f x*cut n (v x) := by
  dsimp only
  have hsup := test_compact D hvc hvz hvp n
  have hv' : ContDiffOn ℝ 1 v D.region := hv.of_le (by norm_num)
  have h := compact_green hu (test_C1 D hvc hvz hvp hv' n) hsup.1 hsup.2
  have he : (fun x=>⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField (test D v n) x⟫_ℝ)
      =ᵐ[volume.restrict D.region] (fun x=>slope n (v x)*⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField v x⟫_ℝ) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [test_grad D hv' n hx,real_inner_smul_right]
  refine ⟨h.1.congr he,(integral_congr_ae he).symm.trans (h.2.trans ?_)⟩
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [hΔ x hx,test,indicator_of_mem hx]

/-- Finite Dirichlet energy from tests supported on strictly positive levels.
    Positivity and continuity at the zero boundary suffice on any bounded open set. -/
theorem grad_L2 (D : Domain) {u f : PlanarPDE.Plane→ℝ}
    (hu : ContDiffOn ℝ 2 u D.region) (hc : ContinuousOn u (closure D.region))
    (hz : EqOn u 0 (frontier D.region)) (hp : ∀x∈D.region,0<u x)
    (hf : ContinuousOn f (closure D.region)) (hpos : ∀ x∈D.region,0 ≤ f x)
    (hΔ : ∀x∈D.region,-Laplacian.laplacian u x=f x) :
    MemLp (DeGiorgi.smoothGradField u) 2 (volume.restrict D.region) := by
  let μ := volume.restrict D.region
  let g := fun x=>‖DeGiorgi.smoothGradField u x‖^2
  let F := fun (n : ℕ) (x : PlanarPDE.Plane)=>slope n (u x)*g x
  have hmeas : AEStronglyMeasurable (DeGiorgi.smoothGradField u) μ :=
    (grad_cont hu).aestronglyMeasurable D.isOpen.measurableSet
  have hgi : AEStronglyMeasurable g μ := hmeas.norm.pow 2
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  refine ⟨hgi,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>sq_nonneg _)).mpr ?_⟩
  have hFn n := level_identity D n hu hu hc hz hp hΔ
  simp only [real_inner_self_eq_norm_sq] at hFn
  let B := ∫ x in D.region,f x*u x
  have hbound n : (∫ x,F n x ∂μ) ≤ B := by
    rw [show (∫ x,F n x ∂μ)=(∫ x in D.region,f x*cut n (u x)) from (hFn n).2]
    apply integral_mono_ae
    · exact ((hf.mul ((cut_C1 n).continuous.comp_continuousOn hc)).integrableOn_compact D.compact).mono_set subset_closure
    · exact ((hf.mul hc).integrableOn_compact D.compact).mono_set subset_closure
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact mul_le_mul_of_nonneg_left (cut_range n (hp x hx).le).2 (hpos x hx)
  have hl n : (∫⁻ x,ENNReal.ofReal (F n x) ∂μ) ≤ ENNReal.ofReal B := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hFn n).1 (Eventually.of_forall
      (fun x=>mul_nonneg (slope_range n _).1 (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have he : (fun x=>ENNReal.ofReal (g x)) =ᵐ[μ]
      (fun x=>liminf (fun n=>ENNReal.ofReal (F n x)) atTop) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    apply Eq.symm
    apply Filter.Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [slope_eventually (hp x hx)] with n hn
    simp [F,hn]
  change (∫⁻ x,ENNReal.ofReal (g x) ∂μ)<⊤
  rw [lintegral_congr_ae he]
  exact lt_of_le_of_lt ((lintegral_liminf_le' (fun n=>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hFn n).1.1.aemeasurable)).trans
      (liminf_le_of_frequently_le (Frequently.of_forall hl))) ENNReal.ofReal_lt_top

/-- Passing to positive levels recovers the untruncated opposite-component test. -/
theorem cross_identity (D : Domain) {u v f : PlanarPDE.Plane→ℝ}
    (hu : ContDiffOn ℝ 2 u D.region) (hv : ContDiffOn ℝ 2 v D.region)
    (hc : ContinuousOn v (closure D.region)) (hz : EqOn v 0 (frontier D.region))
    (hp : ∀ x∈D.region, 0 < v x)
    (hf : ContinuousOn f (closure D.region)) (hf0 : ∀ x∈D.region, 0 ≤ f x)
    (hΔ : ∀ x∈D.region, -Laplacian.laplacian u x=f x)
    (hgu : MemLp (DeGiorgi.smoothGradField u) 2 (volume.restrict D.region))
    (hgv : MemLp (DeGiorgi.smoothGradField v) 2 (volume.restrict D.region)) :
    IntegrableOn (fun x=>⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField v x⟫_ℝ) D.region ∧
    (∫ x in D.region, ⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField v x⟫_ℝ)
      = ∫ x in D.region,f x*v x := by
  let μ := volume.restrict D.region
  let I := fun x=>⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField v x⟫_ℝ
  have hi : Integrable I μ := (hgu.norm.integrable_mul hgv.norm).mono'
    (hgu.1.inner hgv.1) (Eventually.of_forall fun x=>norm_inner_le_norm _ _)
  refine ⟨hi,?_⟩
  have htest n := level_identity D n hu hv hc hz hp hΔ
  have hl := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x=>slope n (v x)*I x) (f:=I) (fun x=>‖I x‖)
    (fun n=>(htest n).1.1) hi.norm (fun n=>Eventually.of_forall fun x=>by
      rw [norm_mul,Real.norm_of_nonneg (slope_range n _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (slope_range n _).2)
    (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [slope_eventually (hp x hx)] with n hn
      simp [hn])
  have hr := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x=>f x*cut n (v x)) (f:=fun x=>f x*v x) (fun x=>f x*v x)
    (fun n=>((hf.mul ((cut_C1 n).continuous.comp_continuousOn hc)).mono subset_closure
      ).aestronglyMeasurable D.isOpen.measurableSet)
    (((hf.mul hc).integrableOn_compact D.compact).mono_set subset_closure)
    (by
      intro n
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have hh := cut_range n (hp x hx).le
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 x hx) hh.1)]
      exact mul_le_mul_of_nonneg_left hh.2 (hf0 x hx))
    (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact tendsto_const_nhds.mul (cut_limit (hp x hx)))
  exact tendsto_nhds_unique (hl.congr (fun n=>(htest n).2)) hr

/-- Both classical Dirichlet equations give the same nonlinear energy on a bounded open set. -/
theorem solution_energy (D : Domain) {p q : ℝ} (hp : 1<p) (hq : 1<q) (s : Solution D p q) :
    IntegrableOn (fun x=>⟪DeGiorgi.smoothGradField s.u x,DeGiorgi.smoothGradField s.v x⟫_ℝ) D.region ∧
    (∫ x in D.region,⟪DeGiorgi.smoothGradField s.u x,DeGiorgi.smoothGradField s.v x⟫_ℝ)
      = ∫ x in D.region,(s.v x)^(p+1) ∧
    (∫ x in D.region,(s.v x)^(p+1)) = ∫ x in D.region,(s.u x)^(q+1) := by
  have hu : ContDiffOn ℝ 2 s.u D.region := fun x hx=>(s.smooth_u x hx).contDiffWithinAt
  have hv : ContDiffOn ℝ 2 s.v D.region := fun x hx=>(s.smooth_v x hx).contDiffWithinAt
  have hf := s.continuous_v.rpow_const (fun _ _=>Or.inr (by linarith : 0≤p))
  have hg := s.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith : 0≤q))
  have hf0 x (hx : x∈D.region) := Real.rpow_nonneg (s.positive_v x hx).le p
  have hg0 x (hx : x∈D.region) := Real.rpow_nonneg (s.positive_u x hx).le q
  have hgu := grad_L2 D hu s.continuous_u s.boundary_u s.positive_u hf hf0 s.equation_u
  have hgv := grad_L2 D hv s.continuous_v s.boundary_v s.positive_v hg hg0 s.equation_v
  have eu := cross_identity D hu hv s.continuous_v s.boundary_v s.positive_v hf hf0 s.equation_u hgu hgv
  have ev := cross_identity D hv hu s.continuous_u s.boundary_u s.positive_u hg hg0 s.equation_v hgv hgu
  have hV : (∫ x in D.region,(s.v x)^p*s.v x) = ∫ x in D.region,(s.v x)^(p+1) :=
    setIntegral_congr_fun D.isOpen.measurableSet (fun x hx=>(Real.rpow_add_one'
      (s.positive_v x hx).le (by linarith : p+1≠0)).symm)
  have hU : (∫ x in D.region,(s.u x)^q*s.u x) = ∫ x in D.region,(s.u x)^(q+1) :=
    setIntegral_congr_fun D.isOpen.measurableSet (fun x hx=>(Real.rpow_add_one'
      (s.positive_u x hx).le (by linarith : q+1≠0)).symm)
  have esym : (∫ x in D.region,⟪DeGiorgi.smoothGradField s.u x,DeGiorgi.smoothGradField s.v x⟫_ℝ)
      = ∫ x in D.region,⟪DeGiorgi.smoothGradField s.v x,DeGiorgi.smoothGradField s.u x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun _=>real_inner_comm _ _)
  exact ⟨eu.1,eu.2.trans hV,(eu.2.trans hV).symm.trans (esym.trans (ev.2.trans hU))⟩

end PlanarArxiv.LevelTest
