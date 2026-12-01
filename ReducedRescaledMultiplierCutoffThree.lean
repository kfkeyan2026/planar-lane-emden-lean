import ReducedKernelInnerSobolev
import ReducedRescaledTestingWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear LinearInverse ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem other_core_weight_zero_closed_cutoff_three {ρ : ℝ} (hρ : 0 < ρ) {χ : ℝ → ℝ}
    (hcut : ∀ s,3*ρ ≤ s → χ s=0) {ξ ζ x : E}
    (hsep : Disjoint (ball ξ (4*ρ)) (ball ζ (4*ρ)))
    (hx : x∈closedBall ξ (3*ρ)) (δ : ℝ) (j : Fin 2) :
    translationTestingWeight χ δ ζ j x=0 := by
  have hx' : x∈ball ξ (4*ρ) :=
    closedBall_subset_ball (by linarith) hx
  have hn : x∉ball ζ (4*ρ) := fun hh => Set.disjoint_left.mp hsep hx' hh
  have hr : 4*ρ ≤ ‖x-ζ‖ := le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hn)
  simp only [translationTestingWeight,hcut _ (by linarith),zero_mul]

theorem projected_source_eq_own_core_cutoff_three {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {χ : ℝ → ℝ} (hcut : ∀ s,3*ρ ≤ s → χ s=0) {ξ : Fin N → E}
    (hsep : ∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (δ : Fin N → ℝ) (c : Fin N×Fin 2 → ℝ) (i : Fin N) {x : E}
    (hx : x∈closedBall (ξ i) (3*ρ)) :
    (∑ j : Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)=
      ∑ l : Fin 2,c (i,l)*translationTestingWeight χ (δ i) (ξ i) l x := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro l _
    rw [other_core_weight_zero_closed_cutoff_three hρ hcut (hsep i j (Ne.symm hji)) hx,mul_zero]
  · simp

theorem rescaled_projected_source_eq_kernel_cutoff_three {N : ℕ} {χ : ℝ → ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R)
    (hone : ∀ s,0 ≤ s → s ≤ ρ → χ s=1)
    (hcut : ∀ s,3*ρ ≤ s → χ s=0) {ξ : Fin N → E}
    (hsep : ∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (δ : Fin N → ℝ) (hδ : ∀ i,0 < δ i) (hscale : ∀ i,δ i*R ≤ ρ)
    (c : Fin N×Fin 2 → ℝ) (i : Fin N) {y : E} (hy : y∈ball (0:E) R) :
    (δ i)^2*(∑j:Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2
      (ξ i+δ i • y))=∑l:Fin 2,c (i,l)*normalizedTranslationKernel l y := by
  have hy' : ‖y‖ < R := by simpa only [mem_ball,dist_zero_right] using hy
  have hx : ξ i+δ i • y∈closedBall (ξ i) (3*ρ) := by
    simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos (hδ i)]
    have hh := (mul_le_mul_of_nonneg_left hy'.le (hδ i).le).trans (hscale i)
    linarith
  rw [projected_source_eq_own_core_cutoff_three hρ hcut hsep δ c i hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [←mul_assoc,mul_comm ((δ i)^2) (c (i,l)),mul_assoc,
    rescaled_translation_weight_eq_kernel hρ (hδ i) hR (hscale i) hone (ξ i) y l hy]

/-- The same actual multiplier source, rescaled on a fixed inner ball, has
genuine first and second weak derivatives with a common W22 bound. Other
centers vanish by the original support and separation; the local cutoff
is identically one by the actual matching scale, internally derived. -/
theorem actual_rescaled_multiplier_w22_uniform_cutoff_three {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {χ : ℝ → ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) {R : ℝ} (hR : 0 < R)
    (hone : ∀ s,0 ≤ s → s ≤ ρ → χ s=1)
    (hcut : ∀ s,3*ρ ≤ s → χ s=0) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      (∀ i j,i≠j → Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ))) →
      ∀ c : Fin N×Fin 2 → ℝ,∀ i:Fin N,
      let δ := Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1))
      ∃ w : DeGiorgi.MemW1pWitness 2
        (fun y => δ^2*(∑j:Fin N×Fin 2,c j*d.testingWeight χ j (d.ξ i+δ • y))) (ball (0:E) R),
      ∃ wd : ∀ j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun y => w.weakGrad y j) (ball (0:E) R),
        w22Size w wd ≤ C*(∑j:Fin N×Fin 2,|c j|) := by
  obtain ⟨P,hP,hscale⟩ := actual_matching_scale_inner_ball (N:=N) (hΩ:=hΩ) (hb:=hb)
    (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K) hk₀ hk hρ hR
  obtain ⟨C,hC,hkernel⟩ := normalizedTranslationKernel_combination_w22_uniform R
  refine ⟨P,C,hP,hC,?_⟩
  intro d hdp hsep c i
  let δ := fun j : Fin N => Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z j).1))
  obtain ⟨w,wd,hw⟩ := hkernel (fun l => c (i,l))
    (fun y => (δ i)^2*(∑j:Fin N×Fin 2,c j*d.testingWeight χ j (d.ξ i+δ i • y))) (by
      intro y hy
      exact rescaled_projected_source_eq_kernel_cutoff_three hρ hR hone hcut hsep δ
        (fun j => Real.exp_pos _) (hscale d hdp) c i hy)
  refine ⟨w,wd,hw.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun l _ => abs_nonneg (c (j,l))))
    (Finset.mem_univ i)

end RadialPower.ReducedEquations
