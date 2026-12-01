import PaperGreenCompactLower
import PaperSourceCompactCore
import PaperClassicalGreenIdentity
import PaperClassicalH01

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- The actual nonnegative Green potential dominates the source mass
on an interior compact core, uniformly over another interior compact. -/
theorem compact_source_potential_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    {S K : Set E} (hS : IsCompact S) (hSD : S⊆D.region)
    (hK : IsCompact K) (hKD : K⊆D.region) :
    ∃c>0,∀f : E→ℝ,ContinuousOn f (closure D.region) →
      (∀y∈D.region,0 ≤ f y) →
      (∫y in D.region,f y)/2 ≤ ∫y in K,f y →
      ∀x∈S,c*(∫y in D.region,f y) ≤ GreenOperator.potential D hg f x := by
  obtain ⟨c,hc,hkernel⟩ := Perron.green_compact_pair_lower D hg hconn hS hSD hK hKD
  refine ⟨c/2,half_pos hc,?_⟩
  intro f hf hf0 hhalf x hx
  have hf2 := ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hr2 : MemLp (fun y=>GreenOperator.K D hg (x,y)) (2:ENNReal)
      (volume.restrict D.region) := by
    simpa only [ENNReal.ofReal_ofNat] using (GreenOperator.uniform_rows D hg 2 (by norm_num)).memLp x
  have hi : IntegrableOn (fun y=>GreenOperator.K D hg (x,y)*f y) D.region :=
    hr2.integrable_mul hf2
  have hfi : IntegrableOn f D.region :=
    ((hf.integrableOn_compact D.compact).mono_set subset_closure)
  have hlo : c*(∫y in K,f y) ≤ ∫y in K,GreenOperator.K D hg (x,y)*f y := by
    rw [←integral_const_mul]
    apply integral_mono_ae ((hfi.mono_set hKD).const_mul c) (hi.mono_set hKD)
    filter_upwards [ae_restrict_mem hK.measurableSet,(volume.restrict K).ae_ne x] with y hy hyx
    have hxy : x≠y := Ne.symm hyx
    have hk : c ≤ GreenOperator.K D hg (x,y) := by
      rw [GreenOperator.K,indicator_of_mem
        (show (x,y)∈GreenOperator.offDiagonal D from ⟨hSD hx,hKD hy,hxy⟩)]
      exact hkernel x hx y hy hxy
    exact mul_le_mul_of_nonneg_right hk (hf0 y (hKD hy))
  have hmono : (∫y in K,GreenOperator.K D hg (x,y)*f y) ≤
      GreenOperator.potential D hg f x := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
      exact mul_nonneg (GreenOperator.kernel_bounds D hg (hSD hx) hy).1 (hf0 y hy)
    · exact Eventually.of_forall hKD
  calc
    c/2*(∫y in D.region,f y)=c*((∫y in D.region,f y)/2) := by ring
    _ ≤ c*(∫y in K,f y) := mul_le_mul_of_nonneg_left hhalf hc.le
    _ ≤ GreenOperator.potential D hg f x := hlo.trans hmono

/-- Uniform interior lower bounds for both actual positive solution
components in terms of their literal nonlinear source masses. -/
theorem actual_solution_interior_source_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    {S : Set E} (hS : IsCompact S) (hSD : S⊆D.region) :
    ∃c>0,∀p q : ℝ,2 ≤ p → 2 ≤ q → ∀Z : Solution D p q,∀x∈S,
      c*(∫y in D.region,(Z.v y)^p) ≤ Z.u x ∧
      c*(∫y in D.region,(Z.u y)^q) ≤ Z.v x := by
  obtain ⟨K,hK,hKD,hhalf⟩ := actual_positive_power_half_mass_core D hg
  obtain ⟨c,hc,hlower⟩ := compact_source_potential_lower D hg hconn hS hSD hK hKD
  refine ⟨c,hc,?_⟩
  intro p q hp hq Z x hx
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  obtain ⟨hu,hv⟩ := GreenOperator.solution_green_identity D hg hp0 hq0 Z
  constructor
  · rw [hu (subset_closure (hSD hx))]
    exact hlower (fun y=>(Z.v y)^p)
      (Z.continuous_v.rpow_const (fun _ _=>Or.inr hp0.le))
      (fun y hy=>Real.rpow_nonneg (Z.positive_v y hy).le p)
      (hhalf p q hp hq Z Z.v (Or.inr rfl) p hp0) x hx
  · rw [hv (subset_closure (hSD hx))]
    exact hlower (fun y=>(Z.u y)^q)
      (Z.continuous_u.rpow_const (fun _ _=>Or.inr hq0.le))
      (fun y hy=>Real.rpow_nonneg (Z.positive_u y hy).le q)
      (hhalf p q hp hq Z Z.u (Or.inl rfl) q hq0) x hx

end PlanarArxiv.BoundaryFlux
