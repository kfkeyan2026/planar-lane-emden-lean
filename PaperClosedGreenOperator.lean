import PaperClosedGreenWeak

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
local notation "r" => ENNReal.ofReal (((2:ℝ)+1)/2)
local notation "s" => ENNReal.ofReal ((2:ℝ)+1)
local instance operatorFiniteDomainMeasure : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance compactClosure : CompactSpace (closure D.region) :=
  isCompact_iff_compactSpace.mp D.compact
local instance operatorSourceExponent : Fact (1 ≤ r) := ⟨by norm_num⟩
local instance operatorRowExponent : Fact (1 ≤ s) := ⟨by norm_num⟩
local instance operatorConjugateExponent : ENNReal.HolderConjugate r s := by
  have h : (((2:ℝ)+1)/2).HolderConjugate ((2:ℝ)+1) := by
    rw [Real.holderConjugate_iff]
    norm_num
  exact h.ennrealOfReal
variable (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)

theorem closed_row_pairing_eq (f : Lp ℝ r μ) (x : E) :
    realLpPairing μ r s f (row D hg ((2:ℝ)+1) (by norm_num) x)=potential D hg f x := by
  rw [realLpPairing_apply]
  apply integral_congr_ae
  have he := ((uniform_rows D hg ((2:ℝ)+1) (by norm_num)).memLp x).coeFn_toLp
  filter_upwards [he] with y hy
  exact (congrArg (fun b => f y*b) hy).trans (mul_comm _ _)

def lpClosedLinear : Lp ℝ r μ →ₗ[ℝ] (closure D.region →ᵇ ℝ) where
  toFun f := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => realLpPairing μ r s f (row D hg ((2:ℝ)+1) (by norm_num) x),
      ((realLpPairing μ r s f).continuous.comp
        (row_continuous D hg ((2:ℝ)+1) (by norm_num))).comp continuous_subtype_val⟩
  map_add' f g := by
    ext x
    exact congrArg (fun L : Lp ℝ s μ →L[ℝ] ℝ => L (row D hg ((2:ℝ)+1) (by norm_num) x))
      ((realLpPairing μ r s).map_add f g)
  map_smul' c f := by
    ext x
    exact congrArg (fun L : Lp ℝ s μ →L[ℝ] ℝ => L (row D hg ((2:ℝ)+1) (by norm_num) x))
      ((realLpPairing μ r s).map_smul c f)

theorem lpClosedLinear_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Lp ℝ r μ,
    ‖lpClosedLinear D hg f‖ ≤ M*‖f‖ := by
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn
    (row_continuous D hg ((2:ℝ)+1) (by norm_num)).continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr
  intro x
  change |realLpPairing μ r s f (row D hg ((2:ℝ)+1) (by norm_num) x)| ≤ |M| * ‖f‖
  exact (realLpPairing_bound μ r s f _).trans (by
    have hb := (hM x x.property).trans (le_abs_self M)
    nlinarith [norm_nonneg f])

def lpClosedOperator : Lp ℝ r μ →L[ℝ] (closure D.region →ᵇ ℝ) :=
  (lpClosedLinear D hg).mkContinuous (lpClosedLinear_bound D hg).choose
    (lpClosedLinear_bound D hg).choose_spec.2

theorem lpClosedOperator_apply (f : Lp ℝ r μ) (x : closure D.region) :
    lpClosedOperator D hg f x=potential D hg f x := closed_row_pairing_eq D hg f x

/-- Compactness in the actual closed-domain uniform norm follows directly
from continuous L3 kernel rows and Arzela-Ascoli. -/
theorem lpClosedOperator_compact : IsCompactOperator (lpClosedOperator D hg) := by
  let J := row D hg ((2:ℝ)+1) (by norm_num)
  have hc : Continuous J := row_continuous D hg _ _
  let Q := realLpPairing μ r s
  let A : Set (closure D.region →ᵇ ℝ) :=
    {g | ∃ f : Lp ℝ r μ, ‖f‖≤1 ∧ ∀x : closure D.region,g x=Q f (J x)}
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn hc.continuousOn
  have hi (f : Lp ℝ r μ) (hf : ‖f‖≤1) (v : Lp ℝ s μ) : |Q f v|≤‖v‖ :=
    (realLpPairing_bound μ r s f v).trans
      ((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (one_mul _))
  have hA : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A
    · rintro g x ⟨f,hf,he⟩
      rw [he x]
      exact abs_le.mp ((hi f hf _).trans (hM x x.property))
    · intro x
      apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      have hnear := (hc.comp continuous_subtype_val).continuousAt (x:=x) (ball_mem_nhds _ hε)
      filter_upwards [hnear] with y hy
      intro g
      obtain ⟨f,hf,he⟩ := g.property
      rw [he x,he y,dist_eq_norm,←map_sub]
      have hyd : dist (J y) (J x)<ε := mem_ball.mp hy
      rw [dist_comm,dist_eq_norm] at hyd
      exact (hi f hf _).trans_lt hyd
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (lpClosedOperator D hg).toLinearMap (show 0<(1:ℝ) by norm_num)).mpr
  apply hA.of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro g ⟨f,hf,rfl⟩
  exact ⟨f,by simpa only [mem_closedBall,dist_zero_right] using hf,fun _ => rfl⟩

/-- The actual continuous-source Green inverse on the original closure. -/
def closedGreenOperator : (closure D.region →ᵇ ℝ) →L[ℝ] (closure D.region →ᵇ ℝ) :=
  (lpClosedOperator D hg).comp (closedDatumLpOperator D.isOpen r)

theorem closedGreenOperator_apply (f : closure D.region →ᵇ ℝ) (x : closure D.region) :
    closedGreenOperator D hg f x=
      potential D hg (closedDatumExtension f) x := by
  rw [closedGreenOperator,ContinuousLinearMap.comp_apply,lpClosedOperator_apply]
  exact potential_congr D hg (closedDatumLpOperator_coeFn D.isOpen r f) x

theorem closedGreenOperator_compact : IsCompactOperator (closedGreenOperator D hg) :=
  (lpClosedOperator_compact D hg).comp_clm _

theorem closedGreenOperator_poisson (f : closure D.region →ᵇ ℝ) :
    IsH01Poisson D.region (closedDatumExtension f)
      (potential D hg (closedDatumExtension f)) := by
  have h := continuous_source_green_isH01 D hg (closedDatumLpOperator D.isOpen r f)
    (closedDatumLpOperator_coeFn D.isOpen r f) (closedDatumExtension f).continuous.continuousOn
  have he := funext (potential_congr D hg (closedDatumLpOperator_coeFn D.isOpen r f))
  rwa [he] at h

theorem closedGreenOperator_continuous_zero (f : closure D.region →ᵇ ℝ) :
    Continuous (potential D hg (closedDatumExtension f)) ∧
      EqOn (potential D hg (closedDatumExtension f)) 0 (frontier D.region) := by
  have h := continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) (closedDatumLpOperator D.isOpen r f)
  have he := funext (potential_congr D hg (closedDatumLpOperator_coeFn D.isOpen r f))
  rwa [he] at h

end PlanarArxiv.GreenOperator
