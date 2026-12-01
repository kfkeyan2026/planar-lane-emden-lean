import PDEEnergyKernelInterface
import CommonConcentrationLogLocalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.OwnMassGreen
open EnergyGrowth CommonConcentration
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual near/far splitting for a bounded positive nonlinear source.
The near term is its literal local power energy, not an assumed local
potential or elliptic bound. -/
theorem localized_raw_power_potential_bound (D : Domain)
    {w : Plane→ℝ} (hw : ContinuousOn w (closure D.region))
    (hwpos : ∀x∈D.region,0<w x) {p R C ρ : ℝ} (hp : 2≤p)
    (hR : 0<R) (hρ : 0<ρ)
    (hkernel : ∀(A : Set Plane)(x : Plane),MeasurableSet A → A⊆ball x R →
      (0≤ᵐ[volume.restrict A] fun y=>Real.log (R/‖x-y‖)) ∧
      MemLp (fun y=>Real.log (R/‖x-y‖)) (ENNReal.ofReal (p+1)) (volume.restrict A) ∧
      (∫y in A,(Real.log (R/‖x-y‖))^(p+1))^(1/(p+1))≤C*(p+1))
    {A : Set Plane} (hA : MeasurableSet A) {x : Plane}
    (hdiam : D.region⊆ball x R)
    (hfar : ∀y∈D.region\A,ρ≤‖x-y‖)
    (hi : IntegrableOn (fun y=>Real.log (R/‖x-y‖)*(w y)^p) D.region) :
    (∫y in D.region,Real.log (R/‖x-y‖)*(w y)^p) ≤
      C*(p+1)*(∫y in D.region∩A,(w y)^(p+1))^(p/(p+1)) +
      max (Real.log (R/ρ)) 0*(∫y in D.region,(w y)^p) := by
  let V := D.region∩A
  have hV : MeasurableSet V := D.isOpen.measurableSet.inter hA
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr
    ((D.compact.isBounded.subset subset_closure).subset inter_subset_left).measure_lt_top.ne
  have hwm : AEStronglyMeasurable w (volume.restrict V) :=
    (hw.mono (inter_subset_left.trans subset_closure)).aestronglyMeasurable hV
  have hw0 : 0≤ᵐ[volume.restrict V] w := by
    filter_upwards [ae_restrict_mem hV] with y hy
    exact (hwpos y hy.1).le
  have hwb : ∀ᵐy∂volume.restrict V,w y≤peak D w := by
    filter_upwards [ae_restrict_mem hV] with y hy
    exact le_peak D hw (subset_closure hy.1)
  obtain ⟨hk0,hkLp,hkb⟩ := hkernel V x hV (inter_subset_left.trans hdiam)
  have hholder := integral_power_source_holder (by linarith : 0<p) hwm hw0 hwb hk0 hkLp
  have hnear : (∫y in V,Real.log (R/‖x-y‖)*(w y)^p) ≤
      C*(p+1)*(∫y in V,(w y)^(p+1))^(p/(p+1)) :=
    hholder.trans (mul_le_mul_of_nonneg_right hkb
      (Real.rpow_nonneg (integral_nonneg_of_ae
        (hw0.mono fun y hy=>Real.rpow_nonneg hy _)) _))
  have hsource : IntegrableOn (fun y=>(w y)^p) D.region :=
    ((hw.rpow_const (fun _ _=>Or.inr (by linarith : 0≤p))).integrableOn_compact D.compact).mono_set subset_closure
  have hb : 0 ≤ max (Real.log (R/ρ)) 0 := le_max_right _ _
  have hfarI : (∫y in D.region\A,Real.log (R/‖x-y‖)*(w y)^p) ≤
      max (Real.log (R/ρ)) 0*(∫y in D.region,(w y)^p) := by
    calc
      _ ≤ ∫y in D.region\A,max (Real.log (R/ρ)) 0*(w y)^p := by
        apply setIntegral_mono_on (hi.mono_set sdiff_subset)
          ((hsource.mono_set sdiff_subset).const_mul _) (D.isOpen.measurableSet.diff hA)
        intro y hy
        have hlog : Real.log (R/‖x-y‖) ≤ max (Real.log (R/ρ)) 0 := by
          apply le_trans _ (le_max_left _ _)
          apply Real.log_le_log (div_pos hR (hρ.trans_le (hfar y hy)))
          exact div_le_div_of_nonneg_left hR.le hρ (hfar y hy)
        exact mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg (hwpos y hy.1).le _)
      _ = max (Real.log (R/ρ)) 0*(∫y in D.region\A,(w y)^p) := integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply setIntegral_mono_set hsource
        · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
          exact Real.rpow_nonneg (hwpos y hy).le _
        · exact Eventually.of_forall (fun _ hy=>hy.1)
  rw [← integral_inter_add_sdiff hA hi]
  exact add_le_add hnear hfarI

/-- The radius and near-field constant depend only on the domain. Both
estimates below follow from the original PDE and the true logarithmic
potential, with the exact local energy retained. -/
theorem actual_local_power_potential_bounds (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃R C : ℝ,0<R ∧ 0<C ∧
      (∀x∈closure D.region,∀y∈closure D.region,‖x-y‖<R) ∧
      ∀{p q : ℝ},2≤p → 2≤q → ∀Z : Solution D p q,
      ∀A : Set Plane,MeasurableSet A → ∀ρ>0,∀x∈closure D.region,
      (∀y∈D.region\A,ρ≤‖x-y‖) →
      Z.u x ≤ C*(p+1)*(∫y in D.region∩A,(Z.v y)^(p+1))^(p/(p+1)) +
        (max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.v y)^p) ∧
      Z.v x ≤ C*(q+1)*(∫y in D.region∩A,(Z.u y)^(q+1))^(q/(q+1)) +
        (max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(Z.u y)^q) := by
  obtain ⟨R,hR,hdiam,hpot⟩ := actual_solution_logarithmic_potential_bound D hg
  obtain ⟨C,hC,hkernel⟩ := logarithmic_kernel_holder_data hR
  refine ⟨R,C/(2*Real.pi),hR,by positivity,hdiam,?_⟩
  intro p q hp hq Z A hA ρ hρ x hx hfar
  have hsub : D.region⊆ball x R := by
    intro y hy
    simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hdiam x hx y (subset_closure hy)
  have hbound (w : Plane→ℝ) (hw : ContinuousOn w (closure D.region))
      (hpos : ∀y∈D.region,0<w y) (b : ℝ) (hb : 2≤b)
      (hi : IntegrableOn (fun y=>(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) D.region) :
      (∫y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) ≤
        (C/(2*Real.pi))*(b+1)*(∫y in D.region∩A,(w y)^(b+1))^(b/(b+1)) +
        (max (Real.log (R/ρ)) 0/(2*Real.pi))*(∫y in D.region,(w y)^b) := by
    have hraw : IntegrableOn (fun y=>Real.log (R/‖x-y‖)*(w y)^b) D.region := by
      apply (hi.const_mul (2*Real.pi)).congr
      apply Eventually.of_forall
      intro y
      field_simp
    have hh := localized_raw_power_potential_bound D hw hpos hb hR hρ
      (fun B z hB hBr=>hkernel B z (b+1) (by linarith) hB hBr) hA hsub hfar hraw
    have he : (∫y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*(w y)^b) =
        (∫y in D.region,Real.log (R/‖x-y‖)*(w y)^b)/(2*Real.pi) := by
      simp_rw [div_mul_eq_mul_div]
      exact integral_div _ _
    rw [he]
    have hd := div_le_div_of_nonneg_right hh (show 0≤2*Real.pi by positivity)
    exact hd.trans_eq (by ring)
  obtain ⟨hu,hv⟩ := hpot (by linarith : 1<p) (by linarith : 1<q) Z x hx
  exact ⟨hu.2.trans (hbound Z.v Z.continuous_v Z.positive_v p hp hu.1),
    hv.2.trans (hbound Z.u Z.continuous_u Z.positive_u q hq hv.1)⟩

end PlanarPDE.OwnMassGreen

