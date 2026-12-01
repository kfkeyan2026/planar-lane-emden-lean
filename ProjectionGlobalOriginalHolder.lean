import ProjectionUniformOriginalPatch
import ProjectionClassicalQuantitativeGluing
import ProjectionClassicalPointwisePoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A bounded original finite-C4 domain has a uniform true C2 Holder estimate
from original data, with a fixed compact ambient source set. No local PDE,
transformed norm, classical representative or target estimate is an input. -/
theorem finite_C4_global_actual_holder_estimate {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {q : ℝ} (hq : 2 < q) :
    ∃ K : Set E,IsCompact K ∧ ∃ C : ℝ,0 < C ∧
      ∀ f P : E → ℝ,ContDiff ℝ 2 f → ∀ M : ℝ,0 ≤ M →
        (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
        ProjectionWeak.IsH01Poisson Ω f P → ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
        ∃ v : E → ℝ,ContDiffOn ℝ 2 v (closure Ω) ∧
          (v =ᵐ[volume.restrict Ω] P) ∧ EqOn v (fun _ => 0) (frontier Ω) ∧
          (∀ x ∈ Ω,-Laplacian.laplacian v x = f x) ∧
          ∀ n : ℕ,n ≤ 2 →
            (∀ y ∈ closure Ω,‖iteratedFDerivWithin ℝ n v (closure Ω) y‖ ≤ C*(M+w12Size hw)) ∧
            (∀ y ∈ closure Ω,∀ z ∈ closure Ω,
              ‖iteratedFDerivWithin ℝ n v (closure Ω) y-
                iteratedFDerivWithin ℝ n v (closure Ω) z‖ ≤ C*(M+w12Size hw)*dist y z^(1-2/q)) := by
  classical
  let I := {x : E // x ∈ closure Ω}
  have hpatch (x : I) := finite_C4_uniform_actual_patch_at hΩ hΩb hgraph hq x.property
  choose U hU hxU K hK A hA hrep using hpatch
  have hcover : closure Ω ⊆ ⋃ i : I,U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hΩb.isCompact_closure.elim_finite_subcover U hU hcover
  let J := {i : I // i ∈ t}
  have hcoverJ : closure Ω ⊆ ⋃ i : J,U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hxi⟩
  let L : Set E := ⋃ i : J,K i.val
  have hLc : IsCompact L := isCompact_iUnion (fun i : J => hK i.val)
  have hq0 : 0 < q := by linarith
  have hα : 0 ≤ 1-2/q := by have := (div_lt_one hq0).2 hq; linarith
  obtain ⟨C,hC,hCb⟩ := compact_same_jet_holder_gluing hΩ hΩb.isCompact_closure
    (fun i : J => U i.val) (fun i => hU i.val) hcoverJ (fun i => A i.val) hα
  refine ⟨L,hLc,C,hC,?_⟩
  intro f P hf M hM hfjet hP hw
  have hlocal (i : J) := hrep i.val f P hf M hM
    (fun y hy n hn => hfjet y (mem_iUnion.mpr ⟨i,hy⟩) n hn) hP hw
  choose v hv hcn ha hs hh using hlocal
  have hw0 := w12Size_nonneg hw
  obtain ⟨g,hg,hga,hgj⟩ := hCb P (M+w12Size hw) (by positivity) v hv ha hcn
    (fun i n hn y hy => hs i y hy n hn)
    (fun i n hn y hy z hz => hh i y hy z hz n hn)
  obtain ⟨z,hz,hza,hzz,_hzp⟩ := finite_C4_classical_Dirichlet_solution hΩ hΩb hgraph hf hP
  have he := continuous_weak_representatives_unique_on_closure hΩ hg.continuousOn hz.continuousOn hga hza
  refine ⟨g,hg,hga,?_,?_,hgj⟩
  · intro x hx
    exact (he (frontier_subset_closure hx)).trans (hzz hx)
  · intro x hx
    exact (poisson_pointwise_of_C2_representative hΩ hf.continuous.continuousOn hP
      (hg.mono subset_closure) hga.symm x hx).1

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
