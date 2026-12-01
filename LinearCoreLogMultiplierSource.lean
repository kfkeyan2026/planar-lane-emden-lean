import LinearCoreLogMultiplier
import LinearCoreLogForcing
import LinearActualKernelRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionCell Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem other_core_translation_weight_zero {ρ:ℝ} (hρ:0<ρ) {χ:ℝ→ℝ}
    (hcut:∀r,3*ρ≤r→χ r=0) {ξ ζ x:E}
    (hsep:Disjoint (ball ξ (4*ρ)) (ball ζ (4*ρ)))
    (hx:x∈ball ξ (3*ρ)) (δ:ℝ) (j:Fin 2) :
    translationTestingWeight χ δ ζ j x=0 := by
  have hx':x∈ball ξ (4*ρ) := ball_subset_ball (by linarith) hx
  have hn:x∉ball ζ (4*ρ) := fun hh=>Set.disjoint_left.mp hsep hx' hh
  have hr:4*ρ≤‖x-ζ‖ := le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hn)
  simp only [translationTestingWeight,hcut _ (by linarith),zero_mul]

theorem core_multiplier_source_log_bound {N:ℕ} {ρ:ℝ} (hρ:0<ρ)
    {χ:ℝ→ℝ} (hχ:Continuous χ) {B:ℝ} (hB:∀r,|χ r|≤B)
    (hcut:∀r,3*ρ≤r→χ r=0) :
    ∃C:ℝ,0<C ∧ ∀δ:Fin N→ℝ,(∀j,0<δ j)→∀ξ:Fin N→E,
      (∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))→
      ∀c:Fin N×Fin 2→ℝ,∀i:Fin N,
      let S:=fun x:E=>∑j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x
      IntegrableOn (fun x:E=>|Real.log (‖x-ξ i‖/δ i)| *|S x|) (ball (ξ i) (3*ρ)) ∧
      (∫x in ball (ξ i) (3*ρ),|Real.log (‖x-ξ i‖/δ i)| *|S x|)≤C*(∑j,|c j|) := by
  classical
  obtain ⟨C,hC,hQ⟩:=translationTestingWeight_log_integrable_bound hχ hB
  refine ⟨C,hC,?_⟩
  intro δ hd ξ hsep c i
  dsimp only
  let L:=fun x:E=>|Real.log (‖x-ξ i‖/δ i)|
  let Q:=fun j:Fin N×Fin 2=>translationTestingWeight χ (δ j.1) (ξ j.1) j.2
  let S:=fun x:E=>∑j,c j*Q j x
  have hQj (j:Fin N×Fin 2):IntegrableOn (fun x:E=>L x*|Q j x|) (ball (ξ i) (3*ρ)) ∧
      (∫x in ball (ξ i) (3*ρ),L x*|Q j x|)≤C := by
    by_cases hj:j.1=i
    · simpa only [L,Q,hj] using ⟨(hQ (δ i) (hd i) (ξ i) j.2).1.integrableOn,
        (hQ (δ i) (hd i) (ξ i) j.2).2.2 (3*ρ)⟩
    · have he:(fun x:E=>L x*|Q j x|)=ᵐ[volume.restrict (ball (ξ i) (3*ρ))] (fun _=>0) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simp only [Q,other_core_translation_weight_zero hρ hcut (hsep i j.1 (Ne.symm hj)) hx,
          abs_zero,mul_zero]
      refine ⟨(integrable_zero E ℝ _).congr he.symm,?_⟩
      rw [integral_congr_ae he,integral_zero]
      exact hC.le
  let T:=fun x:E=>∑j,|c j| *(L x*|Q j x|)
  have hT:IntegrableOn T (ball (ξ i) (3*ρ)) :=
    integrable_finsetSum _ (fun j _=>(hQj j).1.const_mul |c j|)
  have hLm:Measurable L :=
    (Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const (δ i)).measurable).abs
  have hSc:Continuous S := continuous_finsetSum _
    (fun j _=>(translationTestingWeight_continuous hχ (δ j.1) (ξ j.1) j.2).const_mul (c j))
  have hbnd (x:E):L x*|S x|≤T x := by
    calc
      _ ≤ L x*(∑j,|c j*Q j x|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (show 0≤L x from abs_nonneg _)
      _ = _ := by simp only [T,Finset.mul_sum,abs_mul]; congr 1; funext j; ring
  have hi:IntegrableOn (fun x:E=>L x*|S x|) (ball (ξ i) (3*ρ)) := by
    apply hT.mono' (hLm.aestronglyMeasurable.mul hSc.abs.aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by
      change ‖L x*|S x|‖≤T x
      simpa only [Real.norm_eq_abs,abs_mul,abs_abs,L] using hbnd x)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫x in ball (ξ i) (3*ρ),T x := integral_mono_ae hi hT (ae_of_all _ hbnd)
    _ = ∑j,|c j| *(∫x in ball (ξ i) (3*ρ),L x*|Q j x|) := by
      rw [show T=(fun x:E=>∑j,|c j| *(L x*|Q j x|)) from rfl,
        integral_finsetSum _ (fun j _=>(hQj j).1.const_mul |c j|)]
      simp only [integral_const_mul]
    _ ≤ ∑j,|c j| *C := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hQj j).2 (abs_nonneg _))
    _ = _ := by rw [←Finset.sum_mul,mul_comm]

end RadialPower.ProjectedLinear
