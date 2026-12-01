import PaperSignedGreenC1
import PaperClosedGreenC1
import LinearWeakHarmonicPointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear RadialPower.SignedGreen GreenOperator
local notation "E" => PlanarPDE.Plane

theorem continuous_closed_abs_bound {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) {M : ℝ}
    (hb : ∀ᵐx ∂volume.restrict Ω,|f x|≤M) : ∀x∈closure Ω,|f x|≤M := by
  have ho := continuous_source_abs_bound_open hΩ (hf.mono subset_closure) hb
  have he : EqOn (fun x => max |f x| M) (fun _ => M) Ω :=
    fun x hx => max_eq_right (ho x hx)
  have hc := he.of_subset_closure (hf.abs.sup continuousOn_const) continuousOn_const
    subset_closure (Subset.refl _)
  exact fun x hx => max_eq_right_iff.mp (hc hx)

/-- The literal continuous-source potential has the true weak equation and
closed C1 regularity, with one C1 bound chosen before the datum. An essential
bound suffices because the datum is continuous on the original closure. -/
theorem continuous_potential_closed_C1_bound (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃A>0,∀f : E → ℝ,ContinuousOn f (closure D.region) →
      Continuous (potential D hg f) ∧ ContDiffOn ℝ 1 (potential D hg f) (closure D.region) ∧
      IsH01Poisson D.region f (potential D hg f) ∧
      EqOn (potential D hg f) (fun _=>0) (frontier D.region) ∧
      ∀M : ℝ,0≤M → (∀ᵐy ∂volume.restrict D.region,|f y|≤M) →
        ∀x∈closure D.region,|potential D hg f x|+
          ‖fderivWithin ℝ (potential D hg f) (closure D.region) x‖≤A*M := by
  obtain ⟨A,hA,hbound⟩ := closedGreenOperator_uniform_C1 D hg
  refine ⟨A,hA,?_⟩
  intro f hf
  let F := closedContinuousDatum (D.compact.isBounded.subset subset_closure) f hf
  have he : closedDatumExtension F =ᵐ[volume.restrict D.region] f := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [closedDatumExtension_apply F x (subset_closure hx)]
    rfl
  have hpot : potential D hg (closedDatumExtension F)=potential D hg f :=
    funext (potential_congr D hg he)
  have hs : EqOn (closedDatumExtension F) f D.region := by
    intro x hx
    rw [closedDatumExtension_apply F x (subset_closure hx)]
    rfl
  have hc := closedGreenOperator_continuous_zero D hg F
  have hC := closedGreenOperator_closed_C1 D hg F
  have hP := isH01Poisson_source_congr D.isOpen (closedGreenOperator_poisson D hg F) hs
  rw [hpot] at hc hC hP
  refine ⟨hc.1,hC,hP,hc.2,?_⟩
  intro M hM hb x hx
  have hF : ‖F‖≤M := (BoundedContinuousFunction.norm_le hM).mpr (fun y =>
    continuous_closed_abs_bound D.isOpen hf hb y y.property)
  have hh := hbound F x hx
  rw [hpot] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hF hA.le)

/-- The same actual weak solution is classically harmonic wherever its
actual source vanishes. No smoothness of the source outside that open set
is imposed. -/
theorem weak_poisson_harmonic_where_source_zero {Ω O : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hO : IsOpen O)
    {u f : E → ℝ} (hu : IsH01Poisson Ω f u) (hc : Continuous u)
    (hz : ∀x∈Ω∩O,f x=0) :
    ∀x∈Ω∩O,ContDiffAt ℝ 2 u x ∧ Laplacian.laplacian u x=0 := by
  let U : Set E := Ω∩O
  have hU : IsOpen U := hΩ.inter hO
  have hw : ∀φ : E → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ⊆U → (∫y in U,u y*Laplacian.laplacian φ y)=0 := by
    intro φ hφ hφc hφs
    have hLzero (y : E) (hy : y∉U) : Laplacian.laplacian φ y=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy
        (hφs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
    have hd := isH01Poisson_distribution hΩ hb hu ⟨hφ,hφc,hφs.trans inter_subset_left⟩
    have he : (∫y in Ω,u y*Laplacian.laplacian φ y)=
        ∫y in U,u y*Laplacian.laplacian φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hLzero y (fun hz => hy hz.1),mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hLzero y hy,mul_zero])]
    have hf : (∫y in Ω,f y*φ y)=0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun y => by
        change f y*φ y=0
        by_cases hy : y∈U
        · rw [hz y hy,zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (hφs hh)),mul_zero]
    rw [he,hf,neg_zero] at hd
    exact hd
  intro x hx
  have hh := continuous_weak_harmonicAt hU hc hw hx
  exact ⟨hh.1,hh.2.eq_of_nhds⟩

end PlanarArxiv.Construction
