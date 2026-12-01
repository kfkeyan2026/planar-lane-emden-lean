import ProjectionGlobalHolderExponent
import ProjectionClassicalUniqueDiff
import ProjectionClassicalHarmonicUniqueness
import ProjectionLiftingPoissonNorm
import ProjectionAmbientJetHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionWeak
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Every genuine classical harmonic replacement of small C4 lifting data
has small actual closed-domain jets and Holder seminorms. The compact ambient
set and constant are fixed by the domain and exponent before all data. -/
theorem finite_C4_uniform_harmonic_lifting_bound {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : Set V,IsCompact K ∧ ∃ C : ℝ,0 < C ∧
      ∀ (f : V → ℝ),ContDiff ℝ 4 f → ∀ (M : ℝ),0 ≤ M →
      (∀ x ∈ K,∀ n : ℕ,n ≤ 4 → ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
      ∀ (H : V → ℝ),ContDiffOn ℝ 2 H (closure Ω) → HarmonicOnNhd H Ω →
        EqOn H f (frontier Ω) → ∀ n : ℕ,n ≤ 2 →
          (∀ x ∈ closure Ω,‖iteratedFDerivWithin ℝ n H (closure Ω) x‖ ≤ C*M) ∧
          ∀ x ∈ closure Ω,∀ y ∈ closure Ω,
            ‖iteratedFDerivWithin ℝ n H (closure Ω) x-
              iteratedFDerivWithin ℝ n H (closure Ω) y‖ ≤ C*M*dist x y^α := by
  obtain ⟨K,hK,D,hD,hDb⟩ := finite_C4_global_actual_holder_alpha hΩ hΩb hgraph hα hα1
  obtain ⟨R,hR,hball⟩ := hΩb.isCompact_closure.isBounded.subset_closedBall_lt 0 (0 : V)
  obtain ⟨A,hA,hAb⟩ := four_lifting_poisson_uniform_bound hΩ hΩb
  obtain ⟨B,hB,hBb⟩ := within_jet_holder (F := ℝ) (0 : V) R hR α hα.le hα1.le
  let L : Set V := K ∪ closedBall (0 : V) R
  have hL : IsCompact L := hK.union (isCompact_closedBall _ _)
  have hΩL : Ω ⊆ L := fun _ hx => Or.inr (hball (subset_closure hx))
  have huniq := finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph
  refine ⟨L,hL,B+D*(2+A),by positivity,?_⟩
  intro f hf M hM hb H hH hHH hHb n hn
  obtain ⟨hsource,hjet,P,hP,_hPu,hPe⟩ := hAb f hf M hM L hΩL hb
  let w := DeGiorgi.MemW1p.someWitness hP.1.1
  obtain ⟨v,hv,hva,hvz,hvp,hvj⟩ := hDb _ P hsource (2*M) (by positivity)
    (fun x hx j hj => hjet x (Or.inl hx) j hj) hP w
  let G : V → ℝ := fun x => f x-v x
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hG : ContDiffOn ℝ 2 G (closure Ω) := hf2.contDiffOn.sub hv
  have hGH : HarmonicOnNhd G Ω := by
    intro x hx
    refine ⟨((hG.mono subset_closure) x hx).contDiffAt (hΩ.mem_nhds hx),?_⟩
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hvAt := ((hv.mono subset_closure) y hy).contDiffAt (hΩ.mem_nhds hy)
    change Laplacian.laplacian (f-v) y=0
    rw [hf2.contDiffAt.laplacian_sub hvAt]
    have he := hvp y hy
    linarith
  have hGb : EqOn G f (frontier Ω) := by
    intro x hx
    change f x-v x=f x
    rw [hvz hx,sub_zero]
  have he : EqOn H G (closure Ω) := harmonic_unique_on_closure hΩ hΩb
    hH.continuousOn hG.continuousOn hHH hGH (fun x hx => (hHb hx).trans (hGb hx).symm)
  have hFj := hBb (closure Ω) hball huniq f (hf.of_le (by norm_num)) M hM
    (fun x hx j hj => hb x (Or.inr hx) j (by omega)) n hn
  have hVj := hvj n hn
  have hVbound : D*(2*M+w12Size w) ≤ D*(2+A)*M := by
    have hew := hPe w
    nlinarith
  have hn2 : (n : ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  have hjetEq (x : V) (hx : x ∈ closure Ω) :
      iteratedFDerivWithin ℝ n H (closure Ω) x =
        iteratedFDerivWithin ℝ n f (closure Ω) x-
          iteratedFDerivWithin ℝ n v (closure Ω) x := by
    rw [iteratedFDerivWithin_congr he hx n]
    exact iteratedFDerivWithin_sub_apply (hf2.contDiffAt.of_le hn2).contDiffWithinAt
      ((hv x hx).of_le hn2) huniq hx
  constructor
  · intro x hx
    rw [hjetEq x hx]
    exact (norm_sub_le _ _).trans ((add_le_add (hFj.1 x hx)
      ((hVj.1 x hx).trans hVbound)).trans_eq (by ring))
  · intro x hx y hy
    rw [hjetEq x hx,hjetEq y hy]
    have heq : ∀ a b c d : V [×n]→L[ℝ] ℝ,(a-b)-(c-d)=(a-c)-(b-d) := by
      intros; abel
    rw [heq]
    have ht : 0 ≤ dist x y^α := Real.rpow_nonneg dist_nonneg _
    exact (norm_sub_le _ _).trans ((add_le_add (hFj.2 x hx y hy)
      ((hVj.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hVbound ht))).trans_eq (by ring))

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
