import ProjectionExteriorCutoffJets
import ProjectionLaplacianTwoJets
import PaperNonlinearExteriorHolderAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower.ProjectionSpatial RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

theorem bounded_C1_global_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} (hf : ContDiff ℝ 1 f) {B α : ℝ} (hB : 0≤B)
    (hα : 0≤α) (hα1 : α≤1) (hb : ∀x,‖f x‖≤B) (hd : ∀x,‖fderiv ℝ f x‖≤B) :
    ∀x y,‖f x-f y‖≤2*B*dist x y^α := by
  intro x y
  by_cases hsmall:dist x y≤1
  · have hh := (convex_univ : Convex ℝ (univ:Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(hf.differentiable (by norm_num)) x) (fun x _=>hd x) (mem_univ y) (mem_univ x)
    have hp := Real.self_le_rpow_of_le_one dist_nonneg hsmall hα1
    have hbound : ‖f x-f y‖≤B*dist x y := by simpa only [dist_eq_norm] using hh
    have ht := hbound.trans (mul_le_mul_of_nonneg_left hp hB)
    have hpos : 0≤B*dist x y^α := mul_nonneg hB (Real.rpow_nonneg dist_nonneg _)
    nlinarith only [ht,hpos]
  · have hp : 1≤dist x y^α := Real.one_le_rpow (le_of_not_ge hsmall) hα
    have ht := (norm_sub_le (f x) (f y)).trans (add_le_add (hb x) (hb y))
    have hmul := mul_le_mul_of_nonneg_left hp (show 0≤2*B by positivity)
    nlinarith only [ht,hmul]

/-- Smooth cutoff jets give global Holder control of exactly the
coefficients in the Poisson commutator. C4 is required only of the freely
chosen cutoff, never of the boundary of the domain. -/
theorem cutoff_coefficients_of_four_jets {η : E→ℝ} (hη : ContDiff ℝ 4 η)
    {B α : ℝ} (hB : 0≤B) (hα : 0≤α) (hα1 : α≤1)
    (hj : ∀x,∀n:ℕ,n≤4→‖iteratedFDeriv ℝ n η x‖≤B) :
    (∀x,|η x|≤B) ∧ (∀x y,|η x-η y|≤2*B*dist x y^α) ∧
    (∀x,‖fderiv ℝ η x‖+|Laplacian.laplacian η x|≤3*B) ∧
    (∀x y,‖fderiv ℝ η x-fderiv ℝ η y‖+
      |Laplacian.laplacian η x-Laplacian.laplacian η y|≤6*B*dist x y^α) := by
  have hv (x:E) : |η x|≤B := by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hj x 0 (by omega)
  have hd (x:E) : ‖fderiv ℝ η x‖≤B := by simpa only [norm_iteratedFDeriv_one] using hj x 1 (by omega)
  have hdd (x:E) : ‖fderiv ℝ (fderiv ℝ η) x‖≤B := by
    simpa only [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using hj x 2 (by omega)
  have hL (x:E) (n:ℕ) (hn:n≤2) :
      ‖iteratedFDeriv ℝ n (fun x=>-Laplacian.laplacian η x) x‖≤2*B :=
    (norm_iteratedFDeriv_negative_laplacian_le hη x n hn).trans
      (mul_le_mul_of_nonneg_left (hj x (n+2) (by omega)) (by norm_num))
  have hl (x:E) : |Laplacian.laplacian η x|≤2*B := by
    simpa only [norm_iteratedFDeriv_zero,norm_neg,Real.norm_eq_abs] using hL x 0 (by omega)
  have hld (x:E) : ‖fderiv ℝ (fun x=>-Laplacian.laplacian η x) x‖≤2*B := by
    simpa only [norm_iteratedFDeriv_one] using hL x 1 (by omega)
  have hh := bounded_C1_global_holder (hη.of_le (by norm_num)) hB hα hα1
    (fun x=>by simpa only [Real.norm_eq_abs] using hv x) hd
  have hhD := bounded_C1_global_holder
    ((hη.fderiv_right (m:=3) (by norm_num)).of_le (by norm_num)) hB hα hα1 hd hdd
  have hhL := bounded_C1_global_holder
    ((contDiff_negative_laplacian_of_four hη).of_le (by norm_num))
    (show 0≤2*B by positivity) hα hα1
    (fun x=>by simpa only [norm_neg,Real.norm_eq_abs] using hl x) hld
  refine ⟨hv,(by simpa only [Real.norm_eq_abs] using hh),?_,?_⟩
  · intro x
    have h1:=hd x
    have h2:=hl x
    linarith
  · intro x y
    have h1:=hhD x y
    have h2:=hhL x y
    simp only [neg_sub_neg,norm_sub_rev,Real.norm_eq_abs] at h2
    nlinarith only [h1,h2]

/-- Actual translated cutoff jets are uniformly bounded on the whole
plane, since the function is constant outside its fixed-radius ball. -/
theorem exteriorCutoff_global_jets (n:ℕ) {r:ℝ} (hr:0<r) :
    ∃B:ℝ,1≤B ∧ ∀ξ x:E,∀j:ℕ,j≤n→
      ‖iteratedFDeriv ℝ j (exteriorCutoff ξ r hr) x‖≤B := by
  obtain ⟨B,hB,hj⟩:=exteriorCutoff_jets_uniform n r hr r
  refine ⟨B,hB,?_⟩
  intro ξ x j hjn
  by_cases hx:‖x-ξ‖≤r
  · exact hj ξ x hx j hjn
  · have hxhalf : r/2<‖x-ξ‖ := by linarith [lt_of_not_ge hx]
    have hn : (fun y:E=>exteriorCutoff ξ r hr y)=ᶠ[𝓝 x] (fun _=>1) := by
      have hc : ContinuousAt (fun y:E=>‖y-ξ‖) x := by fun_prop
      filter_upwards [hc.eventually (lt_mem_nhds hxhalf)] with y hy
      exact exteriorCutoff_eq_one hr hy.le
    rw [(hn.iteratedFDeriv (𝕜:=ℝ) j).self_of_nhds]
    cases j with
    | zero => simpa using hB
    | succ j => rw [iteratedFDeriv_succ_const]; simpa using (show 0≤B by linarith)

end PlanarArxiv.Construction
