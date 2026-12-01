import PaperCoreLogTail
import LinearCoreGeneralMoment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.LinearInverse RadialPower.ProjectionCell
open RadialPower.Geometric RadialPower.ProjectedLinear RadialPower.ProjectionWeak
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {ho : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N→E)}

/-- The literal positive matched scale in the original background. -/
def cellScale (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (i : Fin N) : ℝ := Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))

def innerPotentialU (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (i : Fin N) (y : E) : ℝ :=
  d.cellScale i ^ 2 * d.potentialU (d.ξ i + d.cellScale i • y)

def innerPotentialV (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (i : Fin N) (y : E) : ℝ :=
  d.cellScale i ^ 2 * d.potentialV (d.ξ i + d.cellScale i • y)

theorem cellScale_pos (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (i : Fin N) : 0 < d.cellScale i := Real.exp_pos _

theorem potentials_continuous (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K) :
    ContinuousOn d.potentialU (closure Ω) ∧ ContinuousOn d.potentialV (closure Ω) := by
  have hU : ContinuousOn d.sumU (closure Ω) :=
    continuousOn_finsetSum _ (fun j _ => (d.hspec j).2.2.1.continuousOn)
  have hV : ContinuousOn d.sumV (closure Ω) :=
    continuousOn_finsetSum _ (fun j _ => (d.hspec j).2.2.2.1.continuousOn)
  exact ⟨(hV.rpow_const (fun _ _ => Or.inr (by linarith [d.hp]))).const_mul _,
    (hU.rpow_const (fun _ _ => Or.inr (by linarith [d.hq]))).const_mul _⟩

theorem potentials_nonnegative (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    {x : E} (hx : x ∈ closure Ω) : 0 ≤ d.potentialU x ∧ 0 ≤ d.potentialV x := by
  have hn := actual_projected_sums_nonnegative ho hb hg d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec x hx
  exact ⟨mul_nonneg (by linarith [d.hp]) (Real.rpow_nonneg hn.2.1 _),
    mul_nonneg (by linarith [d.hq]) (Real.rpow_nonneg hn.1 _)⟩

theorem cellScale_tendsto (hk₀ : 0 < k₀)
    (d : ℕ → ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp : Tendsto (fun n => (d n).p) atTop atTop) (i : Fin N) :
    Tendsto (fun n => (d n).cellScale i) atTop (𝓝 0) :=
  matching_scale_tendsto_of_compact hk₀ hp (fun n => (d n).hκ)
    (fun n => ((d n).hz i).1)

/-- A single decay constant controls both actual scaled coefficients of
every supplied matching background. The density bound is a conclusion. -/
theorem inner_potentials_uniform_majorant {l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (3*ρ) ⊆ Ω) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀ i : Fin N, ∀ y ∈ ball (0:E) (3*ρ/d.cellScale i),
        |d.innerPotentialU i y| ≤ C*(1+‖y‖)^(-m) ∧
        |d.innerPotentialV i y| ≤ C*(1+‖y‖)^(-m) := by
  obtain ⟨P,C,hP,hC,hpot⟩ := uniform_actual_local_potential (n:=N) ho hb hg
    hJ hk₀ hk hm (show 0 ≤ 3*ρ by positivity) hH hCg hCr
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp i y hy
  let δ := d.cellScale i
  let x := d.ξ i + δ • y
  have hd : 0 < δ := d.cellScale_pos i
  have hx : x ∈ ball (d.ξ i) (3*ρ) :=
    (affine_core_mem_iff hd (d.ξ i) y (3*ρ)).mpr hy
  have hxΩ := hinside d.ξ d.hξ i hx
  have hnorm : ‖x-d.ξ i‖ = δ*‖y‖ := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have hn := d.potentials_nonnegative (subset_closure hxΩ)
  have hA : 0 ≤ d.innerPotentialU i y := mul_nonneg (sq_nonneg _) hn.1
  have hB : 0 ≤ d.innerPotentialV i y := mul_nonneg (sq_nonneg _) hn.2
  have hraw := ((hpot d.p d.κ hp d.hκ).2.2 d.hp d.hq d.ξ d.z d.hz
    d.RU d.RV d.hspec d.hmatch i x hxΩ hx (d.herr i x hx) (d.hrem i x hx)).2
  have hbound : d.innerPotentialU i y+d.innerPotentialV i y ≤ C*(1+‖y‖)^(-m) := by
    have hraw' : δ^2*(d.potentialU x+d.potentialV x) ≤ C*(1+‖y‖)^(-m) := by
      simpa only [potentialU,potentialV,projectedPotentialU,projectedPotentialV,
        show Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)) = δ from rfl,
        hnorm,←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] using hraw
    simpa only [innerPotentialU,innerPotentialV,δ,x,mul_add] using hraw'
  rw [abs_of_nonneg hA,abs_of_nonneg hB]
  constructor <;> linarith

end ActualLinearBackground
end PlanarArxiv.Construction
