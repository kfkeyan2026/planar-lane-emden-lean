import PaperKSSourceBudget
import PaperSourceCompactCore

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.KS
local notation "Plane" => PlanarPDE.Plane

private theorem compact_positive_lower {K : Set Plane} (hK : IsCompact K)
    {φ : Plane → ℝ} (hφ : ContinuousOn φ K) (hpos : ∀ x ∈ K, 0 < φ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ φ x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne hφ
    exact ⟨φ x,hpos x hx,hm⟩
  · exact ⟨1,by norm_num,fun x hx => False.elim (hne ⟨x,hx⟩)⟩

theorem weighted_half_mass_bound (D : Domain) {K : Set Plane}
    (hK : IsCompact K) (hKD : K⊆D.region) {f φ : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region)) (hφ : ContinuousOn φ (closure D.region))
    (hf0 : ∀ x ∈ D.region, 0 ≤ f x) (hφ0 : ∀ x ∈ D.region, 0 ≤ φ x)
    {δ B : ℝ} (hδ : 0 < δ) (hlower : ∀ x ∈ K, δ ≤ φ x)
    (hhalf : (∫ x in D.region,f x)/2 ≤ ∫ x in K,f x)
    (hB : (∫ x in D.region,f x*φ x) ≤ B) :
    (∫ x in D.region,f x) ≤ 2*B/δ := by
  have hfi : IntegrableOn f D.region := (hf.integrableOn_compact D.compact).mono_set subset_closure
  have hwi : IntegrableOn (fun x => f x*φ x) D.region :=
    ((hf.mul hφ).integrableOn_compact D.compact).mono_set subset_closure
  have hlo : δ*(∫ x in K,f x) ≤ ∫ x in K,f x*φ x := by
    rw [←integral_const_mul]
    apply integral_mono_ae ((hfi.mono_set hKD).const_mul δ) (hwi.mono_set hKD)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    calc
      δ*f x = f x*δ := mul_comm _ _
      _ ≤ f x*φ x := mul_le_mul_of_nonneg_left (hlower x hx) (hf0 x (hKD hx))
  have hm : (∫ x in K,f x*φ x) ≤ ∫ x in D.region,f x*φ x := by
    apply setIntegral_mono_set hwi
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact mul_nonneg (hf0 x hx) (hφ0 x hx)
    · exact Eventually.of_forall hKD
  apply (le_div_iff₀ hδ).mpr
  have hh := mul_le_mul_of_nonneg_left hhalf hδ.le
  nlinarith

/-- Original-domain uniform L¹ bounds for both nonlinear sources, for all
p,q≥2 and every positive solution. There is no energy or exponent-ratio input. -/
theorem uniform_source_integrals (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ Z : Solution D p q,
      (∫ x in D.region,(Z.v x)^p) ≤ B ∧
      (∫ x in D.region,(Z.u x)^q) ≤ B := by
  obtain ⟨T,_hleast,_hE⟩ := GreenOperator.least_energy_attained D hg
    (by norm_num : (2:ℝ)≤2) (by norm_num : (2:ℝ)≤2) hconn
  obtain ⟨B,hB,hbound⟩ := fixed_test_source_budget D T
  obtain ⟨K,hK,hKD,hhalf⟩ := BoundaryFlux.actual_positive_power_half_mass_core D hg
  obtain ⟨du,hdu,hulo⟩ := compact_positive_lower hK
    (T.continuous_u.mono (hKD.trans subset_closure)) (fun x hx => T.positive_u x (hKD hx))
  obtain ⟨dv,hdv,hvlo⟩ := compact_positive_lower hK
    (T.continuous_v.mono (hKD.trans subset_closure)) (fun x hx => T.positive_v x (hKD hx))
  refine ⟨max (2*B/dv) (2*B/du)+1,by positivity,?_⟩
  intro p q hp hq Z
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hb := hbound p q hp hq Z
  constructor
  · have hv := weighted_half_mass_bound D hK hKD
      (Z.continuous_v.rpow_const fun _ _ => Or.inr hp0.le) T.continuous_v
      (fun x hx => Real.rpow_nonneg (Z.positive_v x hx).le p)
      (fun x hx => (T.positive_v x hx).le) hdv hvlo
      (hhalf p q hp hq Z Z.v (Or.inr rfl) p hp0) hb.1
    exact hv.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  · have hu := weighted_half_mass_bound D hK hKD
      (Z.continuous_u.rpow_const fun _ _ => Or.inr hq0.le) T.continuous_u
      (fun x hx => Real.rpow_nonneg (Z.positive_u x hx).le q)
      (fun x hx => (T.positive_u x hx).le) hdu hulo
      (hhalf p q hp hq Z Z.u (Or.inl rfl) q hq0) hb.2
    exact hu.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))

end PlanarArxiv.KS
