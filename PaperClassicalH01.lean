import PaperClassicalEnergy
import ProjectionGraphCompactTests
import ProjectionH01Closure
import ProjectionWeakVariationalPoisson
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
import DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.Basics

/-! Actual positive classical Dirichlet solutions belong to the literal H01
space. The proof uses positive-level compact C1 truncations and genuine L2
limits, without assuming differentiability on the closed domain. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE DifferentialGeometry.Analysis
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryGeometry
open scoped Topology ContDiff ENNReal InnerProductSpace

namespace PlanarArxiv.ClassicalH01

/-- Compact-closure continuity gives every finite Lp class (and L-infinity). -/
theorem continuous_closed_memLp (D : Domain) {u : PlanarPDE.Plane → ℝ}
    (hc : ContinuousOn u (closure D.region)) (a : ENNReal) :
    MemLp u a (volume.restrict D.region) := by
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨C,hC⟩ := D.compact.exists_bound_of_continuousOn hc
  apply MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet) C
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

theorem continuous_closed_memLp_two (D : Domain) {u : PlanarPDE.Plane → ℝ}
    (hc : ContinuousOn u (closure D.region)) :
    MemLp u 2 (volume.restrict D.region) := by
  apply (memLp_two_iff_integrable_sq
    ((hc.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet)).mpr
  exact ((hc.pow 2).integrableOn_compact D.compact).mono_set subset_closure

/-- The weak-gradient field is the actual classical gradient. -/
def classicalWitness (D : Domain) {u : PlanarPDE.Plane → ℝ}
    (hu : ContDiffOn ℝ 1 u D.region) (hc : ContinuousOn u (closure D.region))
    (hg : MemLp (DeGiorgi.smoothGradField u) 2 (volume.restrict D.region)) :
    DeGiorgi.MemW1pWitness 2 u D.region where
  memLp := continuous_closed_memLp_two D hc
  weakGrad := DeGiorgi.smoothGradField u
  weakGrad_component_memLp := by
    intro i
    exact hg.of_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp_aestronglyMeasurable
      hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => PiLp.norm_apply_le (DeGiorgi.smoothGradField u x) i)
  isWeakGrad := by
    intro i
    simpa only [DeGiorgi.smoothGradField,PiLp.toLp_apply] using
      Sobolev.Euclidean.hasWeakPartialDeriv_of_contDiffOn D.isOpen hu i

/-- Positive-level truncations converge in the true H1 norm; positivity and
zero continuous boundary values suffice on the paper's bounded open domain. -/
theorem positive_classical_memH01 (D : Domain) {u : PlanarPDE.Plane → ℝ}
    (hu : ContDiffOn ℝ 1 u D.region) (hc : ContinuousOn u (closure D.region))
    (hz : EqOn u 0 (frontier D.region)) (hp : ∀ x ∈ D.region, 0 < u x)
    (hg : MemLp (DeGiorgi.smoothGradField u) 2 (volume.restrict D.region)) :
    DeGiorgi.MemH01 u D.region := by
  let w := classicalWitness D hu hc hg
  let φ := LevelTest.test D u
  have hφs n := LevelTest.test_C1 D hc hz hp hu n
  have hφc n := LevelTest.test_compact D hc hz hp n
  let wt n := compactC1Witness D.isOpen (hφs n) (hφc n).1
  apply memH01_of_l2_witness_limit D.isOpen w
    (f := φ) (fun n => compactC1_memH01 D.isOpen (hφs n) (hφc n).1 (hφc n).2) wt
  · apply DeGiorgi.moser_tendsto_eLpNorm_zero_of_dominated w.memLp
    · intro n
      exact (wt n).memLp.aestronglyMeasurable.sub w.memLp.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      change |LevelTest.test D u n x-u x| ≤ u x
      rw [LevelTest.test,indicator_of_mem hx]
      have hh := LevelTest.cut_range n (hp x hx).le
      rw [abs_of_nonpos (sub_nonpos.mpr hh.2)]
      linarith [hh.1]
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      simpa only [φ,LevelTest.test,indicator_of_mem hx,sub_self] using
        (LevelTest.cut_limit (hp x hx)).sub_const (u x)
  · intro i
    apply DeGiorgi.moser_tendsto_eLpNorm_zero_of_dominated hg.norm
    · intro n
      exact ((wt n).weakGrad_component_memLp i).aestronglyMeasurable.sub
        (w.weakGrad_component_memLp i).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      change |DeGiorgi.smoothGradField (LevelTest.test D u n) x i-
        DeGiorgi.smoothGradField u x i| ≤ ‖DeGiorgi.smoothGradField u x‖
      rw [LevelTest.test_grad D hu n hx]
      simp only [PiLp.smul_apply,smul_eq_mul]
      calc
        _ = |LevelTest.slope n (u x)-1| * |DeGiorgi.smoothGradField u x i| := by
          rw [← sub_one_mul,abs_mul]
        _ ≤ 1*|DeGiorgi.smoothGradField u x i| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_le]
          have hs := LevelTest.slope_range n (u x)
          constructor <;> linarith [hs.1,hs.2]
        _ ≤ ‖DeGiorgi.smoothGradField u x‖ := by
          simpa only [one_mul,Real.norm_eq_abs] using
            PiLp.norm_apply_le (DeGiorgi.smoothGradField u x) i
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [LevelTest.slope_eventually (hp x hx)] with n hn
      change 0 = DeGiorgi.smoothGradField (LevelTest.test D u n) x i-
        DeGiorgi.smoothGradField u x i
      rw [LevelTest.test_grad D hu n hx,hn,one_smul,sub_self]

/-- The actual classical equation extends to every H01 test and every true
Sobolev-gradient witness. Finite energy is derived, not assumed. -/
theorem positive_C2_isH01Poisson (D : Domain) {u f : PlanarPDE.Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u D.region) (hc : ContinuousOn u (closure D.region))
    (hz : EqOn u 0 (frontier D.region)) (hp : ∀ x ∈ D.region, 0 < u x)
    (hf : ContinuousOn f (closure D.region)) (hf0 : ∀ x ∈ D.region, 0 ≤ f x)
    (hΔ : ∀ x ∈ D.region, -Laplacian.laplacian u x=f x) :
    IsH01Poisson D.region f u := by
  have hu1 := hu.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg := LevelTest.grad_L2 D hu hc hz hp hf hf0 hΔ
  let w := classicalWitness D hu1 hc hg
  apply isH01Poisson_of_compact_tests D.isOpen (continuous_closed_memLp_two D hf)
    (positive_classical_memH01 D hu1 hc hz hp hg)
  intro hw φ hφ
  have hcomp (i : Fin 2) : (fun x => hw.weakGrad x i) =ᵐ[volume.restrict D.region]
      (fun x => w.weakGrad x i) :=
    (hw.isWeakGrad i).ae_eq D.isOpen (w.isWeakGrad i)
      ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  have he : hw.weakGrad =ᵐ[volume.restrict D.region] DeGiorgi.smoothGradField u := by
    filter_upwards [ae_all_iff.mpr hcomp] with x hx
    ext i
    exact hx i
  have ht := LevelTest.compact_green hu
    (hφ.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hφ.2.1 hφ.2.2
  calc
    _ = ∫ x in D.region, ⟪DeGiorgi.smoothGradField u x,DeGiorgi.smoothGradField φ x⟫_ℝ :=
      integral_congr_ae (he.mono fun x hx => by rw [hx])
    _ = ∫ x in D.region, (-Laplacian.laplacian u x)*φ x := ht.2
    _ = _ := setIntegral_congr_fun D.isOpen.measurableSet (fun x hx => by rw [hΔ x hx])

/-- The original positive real exponents suffice for both equations. -/
theorem solution_isH01Poisson (D : Domain) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (s : Solution D p q) :
    IsH01Poisson D.region (fun x => (s.v x)^p) s.u ∧
    IsH01Poisson D.region (fun x => (s.u x)^q) s.v := by
  constructor
  · exact positive_C2_isH01Poisson D
      (fun x hx => (s.smooth_u x hx).contDiffWithinAt) s.continuous_u s.boundary_u s.positive_u
      (s.continuous_v.rpow_const fun _ _ => Or.inr hp.le)
      (fun x hx => Real.rpow_nonneg (s.positive_v x hx).le p) s.equation_u
  · exact positive_C2_isH01Poisson D
      (fun x hx => (s.smooth_v x hx).contDiffWithinAt) s.continuous_v s.boundary_v s.positive_v
      (s.continuous_u.rpow_const fun _ _ => Or.inr hq.le)
      (fun x hx => Real.rpow_nonneg (s.positive_u x hx).le q) s.equation_v

/-- In particular the original nonlinear sources are in L2 and L4. -/
theorem solution_sources_memLp (D : Domain) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (s : Solution D p q) (a : ENNReal) :
    MemLp (fun x => (s.v x)^p) a (volume.restrict D.region) ∧
    MemLp (fun x => (s.u x)^q) a (volume.restrict D.region) := by
  exact ⟨continuous_closed_memLp D
    (s.continuous_v.rpow_const fun _ _ => Or.inr hp.le) a,
    continuous_closed_memLp D (s.continuous_u.rpow_const fun _ _ => Or.inr hq.le) a⟩

end PlanarArxiv.ClassicalH01
