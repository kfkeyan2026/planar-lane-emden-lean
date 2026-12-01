import PaperCentersZeroMultiplierPDE
import NonlinearClassicalHessianLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem classical_weak_gradient_ae {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    w.weakGrad =ᵐ[volume.restrict Ω] DeGiorgi.smoothGradField f := by
  have hh := ae_all_iff.mpr (weakGrad_ae_eq_classicalPartial hΩ hf w)
  filter_upwards [hh] with x hx
  ext i
  exact hx i

/-- Testing the actual two variational equations against the opposite
component gives the exact original energy equalities, with the classical
gradient and genuinely integrable energy densities. -/
theorem actual_family_zero_multiplier_cross_energy {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc p : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (t : Icc k₀ k₁ × K) (hcz : ∀ j, a.c t j = 0) :
    IntegrableOn (fun x => (a.correctedV t x)^(p+1)) Ω ∧
    IntegrableOn (fun x => (a.correctedU t x)^((t.1 : ℝ)*p+1)) Ω ∧
    IntegrableOn (fun x => ⟪DeGiorgi.smoothGradField (a.correctedU t) x,
      DeGiorgi.smoothGradField (a.correctedV t) x⟫_ℝ) Ω ∧
    p*(∫ x in Ω, ⟪DeGiorgi.smoothGradField (a.correctedU t) x,
      DeGiorgi.smoothGradField (a.correctedV t) x⟫_ℝ)=p*(∫ x in Ω,(a.correctedV t x)^(p+1)) ∧
    p*(∫ x in Ω,(a.correctedV t x)^(p+1))=
      p*(∫ x in Ω,(a.correctedU t x)^((t.1 : ℝ)*p+1)) := by
  have hp : 1 < p := by simpa only [a.hdp] using (a.d t).hp
  have hq : 1 < (t.1 : ℝ)*p := by simpa only [a.hdp,a.hdk] using (a.d t).hq
  have hc := a.zero_multiplier_original_pde hχ hnear t hcz
  have hP := actual_closed_fixed_point_poisson hΩ hb hgraph (a.d t)
    hχ.continuous (a.z t) (a.c t) (a.solution t)
  have hPu : IsH01Poisson Ω (fun x => (a.correctedV t x)^p) (a.correctedU t) := by
    apply isH01Poisson_source_congr hΩ hP.1
    intro x hx
    change (max (a.correctedV t x) 0)^(a.d t).p+(∑j,a.c t j*(a.d t).testingWeight χ j x)=(a.correctedV t x)^p
    simp only [hcz,zero_mul,Finset.sum_const_zero,add_zero,a.hdp,
      max_eq_left (hc.2.2.1 x (subset_closure hx)).2]
  have hPv : IsH01Poisson Ω (fun x => (a.correctedU t x)^((t.1 : ℝ)*p)) (a.correctedV t) := by
    apply isH01Poisson_source_congr hΩ hP.2.1
    intro x hx
    change (max (a.correctedU t x) 0)^((a.d t).κ*(a.d t).p)+(∑j,a.c t j*(a.d t).testingWeight χ j x)=(a.correctedU t x)^((t.1:ℝ)*p)
    simp only [hcz,zero_mul,Finset.sum_const_zero,add_zero,a.hdp,a.hdk,
      max_eq_left (hc.2.2.1 x (subset_closure hx)).1]
  let wu := DeGiorgi.MemW1p.someWitness hPu.1.1
  let wv := DeGiorgi.MemW1p.someWitness hPv.1.1
  have eu := hPu.2 wu _ hPv.1 wv
  have ev := hPv.2 wv _ hPu.1 wu
  have hgu := classical_weak_gradient_ae hΩ (hc.1.of_le (by norm_num)) wu
  have hgv := classical_weak_gradient_ae hΩ (hc.2.1.of_le (by norm_num)) wv
  have hgrad : (fun x => ⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ) =ᵐ[volume.restrict Ω]
      (fun x => ⟪DeGiorgi.smoothGradField (a.correctedU t) x,DeGiorgi.smoothGradField (a.correctedV t) x⟫_ℝ) := by
    filter_upwards [hgu,hgv] with x hu hv
    rw [hu,hv]
  have hVpow : (fun x => (a.correctedV t x)^p*a.correctedV t x) =ᵐ[volume.restrict Ω]
      (fun x => (a.correctedV t x)^(p+1)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (Real.rpow_add_one' (hc.2.2.1 x (subset_closure hx)).2 (by linarith : p+1≠0)).symm
  have hUpow : (fun x => (a.correctedU t x)^((t.1 : ℝ)*p)*a.correctedU t x) =ᵐ[volume.restrict Ω]
      (fun x => (a.correctedU t x)^((t.1 : ℝ)*p+1)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (Real.rpow_add_one' (hc.2.2.1 x (subset_closure hx)).1
      (by linarith : (t.1 : ℝ)*p+1≠0)).symm
  have hgweak : Integrable (fun x => ⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ) (volume.restrict Ω) :=
    (wu.weakGrad_memLp.norm.integrable_mul wv.weakGrad_memLp.norm).mono'
      (wu.weakGrad_memLp.1.inner wv.weakGrad_memLp.1)
      (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have hgint := hgweak.congr hgrad
  have eqV : (∫ x in Ω, ⟪DeGiorgi.smoothGradField (a.correctedU t) x,
      DeGiorgi.smoothGradField (a.correctedV t) x⟫_ℝ) = ∫ x in Ω,(a.correctedV t x)^(p+1) :=
    (integral_congr_ae hgrad).symm.trans (eu.2.trans (integral_congr_ae hVpow))
  have esym : (∫ x in Ω, ⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ)=
      ∫ x in Ω, ⟪wv.weakGrad x,wu.weakGrad x⟫_ℝ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => real_inner_comm _ _
  have eqU : (∫ x in Ω,(a.correctedV t x)^(p+1))=
      ∫ x in Ω,(a.correctedU t x)^((t.1 : ℝ)*p+1) :=
    (integral_congr_ae hVpow).symm.trans (eu.2.symm.trans
      (esym.trans (ev.2.trans (integral_congr_ae hUpow))))
  exact ⟨eu.1.congr hVpow,ev.1.congr hUpow,hgint,congrArg (fun s => p*s) eqV,
    congrArg (fun s => p*s) eqU⟩

end PlanarArxiv.Construction
