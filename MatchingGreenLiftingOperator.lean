import ProjectionHarmonicLiftingNorm
import ProjectionClassicalGreenRegularPart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.MatchingGreen
open RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual globally C4 scalar data, as a real vector subspace. -/
def liftingData : Submodule ℝ (V → ℝ) where
  carrier := {f | ContDiff ℝ 4 f}
  zero_mem' := by change ContDiff ℝ 4 (fun _ : V => (0 : ℝ)); exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ 4 f at hf
    change ContDiff ℝ 4 g at hg
    exact hf.add hg
  smul_mem' := by
    intro a f hf
    change ContDiff ℝ 4 f at hf
    exact hf.const_smul a

/-- The actual variational replacement and boundary regularity construct the
classical harmonic extension; no solution or estimate is an input. -/
theorem lifting_exists {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (f : liftingData) :
    ∃ H : V → ℝ, ContDiffOn ℝ 2 H (closure Ω) ∧ HarmonicOnNhd H Ω ∧
      EqOn H f (frontier Ω) := by
  have hf : ContDiff ℝ 4 (f : V → ℝ) := f.property
  obtain ⟨h,hh,ht,_⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb
    (hf.of_le (by norm_num))
  obtain ⟨H,hH,_,hb,hHH,_⟩ := finite_C4_classical_harmonic_replacement
    hΩ hΩb hgraph f.property hh ht
  exact ⟨H,hH,hHH,hb⟩

/-- A choice of the actual extension. Only its restriction to closure Omega is
canonical, and the linear map below uses exactly this restriction. -/
def lifting {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (f : liftingData) : V → ℝ :=
  (lifting_exists hΩ hΩb hgraph f).choose

theorem lifting_spec {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (f : liftingData) :
    ContDiffOn ℝ 2 (lifting hΩ hΩb hgraph f) (closure Ω) ∧
      HarmonicOnNhd (lifting hΩ hΩb hgraph f) Ω ∧
      EqOn (lifting hΩ hΩb hgraph f) f (frontier Ω) :=
  (lifting_exists hΩ hΩb hgraph f).choose_spec

/-- The genuine Dirichlet extension is linear on the actual closed domain. -/
def liftingMap {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    liftingData →ₗ[ℝ] C(closure Ω, ℝ) where
  toFun f := ⟨fun x => lifting hΩ hΩb hgraph f x,
    (lifting_spec hΩ hΩb hgraph f).1.continuousOn.domRestrict⟩
  map_add' f g := by
    ext x
    obtain ⟨hf,hfH,hfb⟩ := lifting_spec hΩ hΩb hgraph f
    obtain ⟨hg,hgH,hgb⟩ := lifting_spec hΩ hΩb hgraph g
    obtain ⟨hfg,hfgH,hfgb⟩ := lifting_spec hΩ hΩb hgraph (f+g)
    exact harmonic_unique_on_closure hΩ hΩb hfg.continuousOn
      (hf.continuousOn.add hg.continuousOn) hfgH
      (fun y hy => (hfH y hy).add (hgH y hy))
      (fun y hy => by simpa only [Pi.add_apply,Submodule.coe_add,hfb hy,hgb hy] using hfgb hy)
      x.property
  map_smul' a f := by
    ext x
    obtain ⟨hf,hfH,hfb⟩ := lifting_spec hΩ hΩb hgraph f
    obtain ⟨haf,hafH,hafb⟩ := lifting_spec hΩ hΩb hgraph (a • f)
    exact harmonic_unique_on_closure hΩ hΩb haf.continuousOn
      (hf.continuousOn.const_smul a) hafH
      (fun y hy => (hfH y hy).const_smul)
      (fun y hy => by simpa only [Pi.smul_apply,Submodule.coe_smul,hfb hy] using hafb hy)
      x.property

/-- One fixed compact set controls all actual spatial jets of the linear
extension. The compact set and constant precede all boundary data and sizes. -/
theorem lifting_uniform_jets {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : Set V, IsCompact K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (f : liftingData) (M : ℝ), 0 ≤ M →
      (∀ x ∈ K, ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (f : V → ℝ) x‖ ≤ M) →
      ∀ n : ℕ, n ≤ 2 →
        (∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ n
          (lifting hΩ hΩb hgraph f) (closure Ω) x‖ ≤ C*M) ∧
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          ‖iteratedFDerivWithin ℝ n (lifting hΩ hΩb hgraph f) (closure Ω) x-
            iteratedFDerivWithin ℝ n (lifting hΩ hΩb hgraph f) (closure Ω) y‖ ≤
              C*M*dist x y^α := by
  obtain ⟨K,hK,C,hC,hb⟩ := finite_C4_uniform_harmonic_lifting_bound hΩ hΩb hgraph hα hα1
  refine ⟨K,hK,C,hC,?_⟩
  intro f M hM hj n hn
  obtain ⟨hf,hfH,hfb⟩ := lifting_spec hΩ hΩb hgraph f
  exact hb f f.property M hM hj _ hf hfH hfb n hn

end RadialPower.MatchingGreen
