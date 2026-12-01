import NonlinearClosedBackground
import LinearPlaneHarmonicJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonicOnNhd_sub_of_laplacian_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E→ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (he : ∀x∈Ω,Laplacian.laplacian f x=Laplacian.laplacian g x) :
    HarmonicOnNhd (fun x=>f x-g x) Ω := by
  intro x hx
  refine ⟨((hf x hx).contDiffAt (hΩ.mem_nhds hx)).sub
    ((hg x hx).contDiffAt (hΩ.mem_nhds hx)),?_⟩
  filter_upwards [hΩ.mem_nhds hx] with y hy
  change Laplacian.laplacian (f-g) y=0
  rw [((hf y hy).contDiffAt (hΩ.mem_nhds hy)).laplacian_sub
    ((hg y hy).contDiffAt (hΩ.mem_nhds hy))]
  exact sub_eq_zero.mpr (he y hy)

end RadialPower.NonlinearFixedPoint
namespace RadialPower.LinearInverse.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

def cellSumU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>∑j,matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x
def cellSumV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>∑j,matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x

def harmonicOffsetU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>d.sumU x-d.cellSumU x
def harmonicOffsetV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>d.sumV x-d.cellSumV x

theorem cell_sums_contDiff (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContDiff ℝ 2 d.cellSumU ∧ ContDiff ℝ 2 d.cellSumV :=
  ⟨ContDiff.sum (fun j _=>(matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1),
    ContDiff.sum (fun j _=>(matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2)⟩

theorem projected_sums_contDiffOn (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContDiffOn ℝ 2 d.sumU (closure Ω) ∧ ContDiffOn ℝ 2 d.sumV (closure Ω) :=
  ⟨ContDiffOn.sum (fun j _=>(d.hspec j).2.2.1),
    ContDiffOn.sum (fun j _=>(d.hspec j).2.2.2.1)⟩

theorem cell_sums_equations (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (x:E) :
    -Laplacian.laplacian d.cellSumU x=∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p ∧
    -Laplacian.laplacian d.cellSumV x=∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p) := by
  have he (j:Fin N) := (actual_defined_physical_cells (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq)
    d.hp d.hq (d.p*concentrationRate d.κ+(d.z j).1) (d.ξ j)).2.2 x
  constructor
  · unfold cellSumU
    rw [laplacian_finite_sum_at Finset.univ _ x (fun j _=>
      (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.contDiffAt),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _=>(he j).1)
  · unfold cellSumV
    rw [laplacian_finite_sum_at Finset.univ _ x (fun j _=>
      (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.contDiffAt),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _=>(he j).2)

/-- The actual projection minus the sum of the original physical cells is
harmonic. This follows from their genuine equations, independently of all
matching-error, Hessian or harmonic-remainder bounds. -/
theorem harmonic_offsets (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    HarmonicOnNhd d.harmonicOffsetU Ω ∧ HarmonicOnNhd d.harmonicOffsetV Ω := by
  have hp := actual_projected_sum_equations hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV
    (fun j=>⟨(d.hspec j).1,(d.hspec j).2.1,(d.hspec j).2.2.1,(d.hspec j).2.2.2.1⟩)
  have hu := d.projected_sums_contDiffOn.1.mono subset_closure
  have hv := d.projected_sums_contDiffOn.2.mono subset_closure
  constructor
  · apply harmonicOnNhd_sub_of_laplacian_eq hΩ hu d.cell_sums_contDiff.1.contDiffOn
    intro x hx
    have he := (hp x hx).1.trans (d.cell_sums_equations x).1.symm
    exact neg_injective he
  · apply harmonicOnNhd_sub_of_laplacian_eq hΩ hv d.cell_sums_contDiff.2.contDiffOn
    intro x hx
    have he := (hp x hx).2.trans (d.cell_sums_equations x).2.symm
    exact neg_injective he

end RadialPower.LinearInverse.ActualLinearBackground
