import ReducedRescaledMultiplierCutoffThree
import ReducedKernelInnerSobolev
import PaperNonlinearMatchingScale

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same actual multiplier source, rescaled on a fixed inner ball, has
genuine first and second weak derivatives with a common W22 bound. Other
centers vanish by the original support and separation; the local cutoff
is identically one by the actual matching scale, internally derived. -/
theorem actual_rescaled_multiplier_w22_uniform_cutoff_three {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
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

end PlanarArxiv.Construction
