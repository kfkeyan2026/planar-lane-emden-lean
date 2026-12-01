import PaperConstructionSourceHolder
import PaperConstructionLiftingRegularity
import PaperC2HolderUniform
import ProjectionAmbientJetHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear RadialPower.SharpSchauder
open RadialPower.ProjectionBoundaryRegularity RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform actual harmonic lifting on the original C2,alpha domain.
C4 regularity belongs only to the explicitly constructed ambient datum.
The compact set and constant are selected before the datum and its size. -/
theorem uniform_harmonic_lifting_bound {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα : 0<α) (hα1 : α<1) (hα₀ : α≤α₀) :
    ∃ K : Set E,IsCompact K ∧ ∃ C : ℝ,0<C ∧
      ∀ f : E→ℝ,ContDiff ℝ 4 f → ∀M : ℝ,0 ≤ M →
      (∀x∈K,∀n : ℕ,n≤4 → ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
      ∀H : E→ℝ,ContDiffOn ℝ 2 H (closure Ω) → HarmonicOnNhd H Ω →
        EqOn H f (frontier Ω) → ∀n : ℕ,n≤2 →
        (∀x∈closure Ω,‖iteratedFDerivWithin ℝ n H (closure Ω) x‖ ≤ C*M) ∧
        ∀x∈closure Ω,∀y∈closure Ω,
          ‖iteratedFDerivWithin ℝ n H (closure Ω) x-
            iteratedFDerivWithin ℝ n H (closure Ω) y‖ ≤ C*M*dist x y^(α:ℝ) := by
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,ho,hb.isCompact_closure,hne⟩
    obtain ⟨C,hC,hGreen⟩ := SchauderBridge.originalHolderGreen_uniform D hg hgraph hα hα1 hα₀
    obtain ⟨R,hR,hball⟩ := hb.isCompact_closure.isBounded.subset_closedBall_lt 0 (0:E)
    obtain ⟨B,hB,hBj⟩ := within_jet_holder (F:=ℝ) (0:E) R hR (α:ℝ) α.coe_nonneg
      (by exact_mod_cast hα1.le)
    have hUD := finite_C2_uniqueDiffOn_closure ho hg
    refine ⟨closedBall (0:E) R,isCompact_closedBall _ _,B+8*C,by positivity,?_⟩
    intro f hf M hM hj H hH hHH hHb n hn
    obtain ⟨F,hF,hFn⟩ := negative_laplacian_holder_data D hball hα1.le hf hM hj
    let v := SchauderBridge.originalHolderGreen D hg hα F
    have hregular := SchauderBridge.originalHolderGreen_regular D hg hα hα1 F
    have hV := hGreen F
    have hv : ContDiffOn ℝ 2 v (closure Ω) := hV.1
    have heSource : EqOn (closedDatumExtension (holderToBoundedContinuous hα F))
        (fun x=> -Laplacian.laplacian f x) Ω := by
      intro x hx
      rw [closedDatumExtension_apply _ x (subset_closure hx),holderToBoundedContinuous_apply]
      exact hF ⟨x,subset_closure hx⟩
    have hPv : IsH01Poisson Ω (fun x=> -Laplacian.laplacian f x) v :=
      isH01Poisson_source_congr ho hregular.2.2.1 heSource
    have hvP := poisson_pointwise_of_C2_representative ho
      (contDiff_negative_laplacian_of_four hf).continuous.continuousOn hPv
      (hv.mono subset_closure) (Filter.EventuallyEq.rfl : v =ᵐ[volume.restrict Ω] v)
    let G : E→ℝ := fun x=>f x-v x
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    have hG : ContDiffOn ℝ 2 G (closure Ω) := hf2.contDiffOn.sub hv
    have hGH : HarmonicOnNhd G Ω := by
      intro x hx
      refine ⟨((hG.mono subset_closure) x hx).contDiffAt (ho.mem_nhds hx),?_⟩
      filter_upwards [ho.mem_nhds hx] with y hy
      have hvAt := ((hv.mono subset_closure) y hy).contDiffAt (ho.mem_nhds hy)
      change Laplacian.laplacian (f-v) y=0
      rw [hf2.contDiffAt.laplacian_sub hvAt]
      have he := (hvP y hy).1
      linarith
    have hGb : EqOn G f (frontier Ω) := by
      intro x hx
      change f x-v x=f x
      have hvzero : v x=0 := hregular.2.1 hx
      rw [hvzero,sub_zero]
    have he : EqOn H G (closure Ω) := harmonic_unique_on_closure ho hb
      hH.continuousOn hG.continuousOn hHH hGH (fun x hx=>(hHb hx).trans (hGb hx).symm)
    have hFj := hBj (closure Ω) hball hUD f (hf.of_le (by norm_num)) M hM
      (fun x hx j h=>hj x hx j (by omega)) n hn
    have hVj := ActualC2HolderBound.iterated_jets hUD hV
    have hVbound : C*‖F‖ ≤ 8*C*M := by
      nlinarith only [mul_le_mul_of_nonneg_left hFn hC.le]
    have hn2 : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
    have hjetEq (x : E) (hx : x∈closure Ω) :
        iteratedFDerivWithin ℝ n H (closure Ω) x=
        iteratedFDerivWithin ℝ n f (closure Ω) x-
          iteratedFDerivWithin ℝ n v (closure Ω) x := by
      rw [iteratedFDerivWithin_congr he hx n]
      exact iteratedFDerivWithin_sub_apply (hf2.contDiffAt.of_le hn2).contDiffWithinAt
        ((hv x hx).of_le hn2) hUD hx
    constructor
    · intro x hx
      rw [hjetEq x hx]
      exact (norm_sub_le _ _).trans ((add_le_add (hFj.1 x hx)
        ((hVj.1 x hx n hn).trans hVbound)).trans_eq (by ring))
    · intro x hx y hy
      rw [hjetEq x hx,hjetEq y hy]
      have hsub : ∀a b c d : E [×n]→L[ℝ] ℝ,(a-b)-(c-d)=(a-c)-(b-d) := by
        intros; abel
      rw [hsub]
      have ht : 0 ≤ dist x y^(α:ℝ) := Real.rpow_nonneg dist_nonneg _
      exact (norm_sub_le _ _).trans ((add_le_add (hFj.2 x hx y hy)
        ((hVj.2 x hx y hy n hn).trans (mul_le_mul_of_nonneg_right hVbound ht))).trans_eq (by ring))
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅,isCompact_empty,1,zero_lt_one,?_⟩
    intro f hf M hM hj H hH hHH hHb n hn
    constructor
    · intro x hx
      simp only [he,closure_empty,mem_empty_iff_false] at hx
    · intro x hx
      simp only [he,closure_empty,mem_empty_iff_false] at hx

end PlanarArxiv.Construction
