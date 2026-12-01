import PaperC2HolderLowerSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff

namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem localized_C2Holder_graph_lower_source_holder (n : ℕ) (hn : 2 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hαn : (α:ℝ) ≤ 1-2/((2*n:ℕ):ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
      ∀ {θ : E → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        (∀ x ∈ tsupport θ, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
      ∀ {c : E}, 0 ≤ c 1 → ∀ {r : ℝ}, 0 < r →
        EqOn θ (fun _ => 1) (ball c r ∩ HP) →
      ∀ {Kchi : ℝ≥0}, HolderOnWith Kchi α (fun x : E => deriv (deriv χ) (x 0))
        (closedBall c r ∩ {x : E | 0 ≤ x 1}) →
      ∀ {η : E → ℝ}, ContDiff ℝ 3 η →
      ∀ {f P : E → ℝ}, Continuous f → ContDiffOn ℝ 1 P (closure Ω) →
        IsH01Poisson Ω f P →
      ∀ {Kf : ℝ≥0}, HolderOnWith Kf α f (closure Ω) →
      ∃ K : ℝ≥0, HolderOnWith K α
        (graphLowerSource χ η (f ∘ euclideanGraphLift χ) (P ∘ euclideanGraphLift χ)
          (closedBall c r ∩ {x : E | 0 ≤ x 1}))
        (closedBall c r ∩ {x : E | 0 ≤ x 1}) := by
  obtain ⟨δ,hδ,hδ1,hgrad⟩ := localized_graph_actual_gradient_holder n hn
  refine ⟨δ,hδ,hδ1,?_⟩
  intro Ω hΩ hb hUD χ hχ hχc hs θ hθ hθc hdom c hc r hr hθone Kchi hχH η hη f P hf hPC hP Kf hfH
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  obtain ⟨C,hC,_,hCpair⟩ := hgrad hΩ hb hUD hχ2 hχc hs hθ hθc hdom hc hr hθone hf hPC hP
  let S := closedBall c r ∩ {x : E | 0 ≤ x 1}
  have hSc : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hSconv : Convex ℝ S := (convex_closedBall c r).inter
    (convex_halfSpace_ge (show IsLinearMap ℝ (fun x : E => x 1) from
      ⟨by intros; rfl,by intros; rfl⟩) 0)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hg := euclideanGraphLift_contDiff hχ1
  have hmap : MapsTo (euclideanGraphLift χ) (ball c r ∩ HP) Ω := by
    intro x hx
    have hxθ : x ∈ tsupport θ := subset_closure (by
      show θ x ≠ 0
      rw [hθone hx]
      norm_num)
    exact (hdom x hxθ).mpr hx.2
  have hmcl : MapsTo (euclideanGraphLift χ) S (closure Ω) := by
    change closedBall c r ∩ {x : E | 0 ≤ x 1} ⊆ euclideanGraphLift χ ⁻¹' closure Ω
    rw [← (halfBall_geometry hc hr).2.2.1]
    exact closure_minimal (fun x hx => subset_closure (hmap hx))
      (isClosed_closure.preimage hg.continuous)
  have hu : ContDiffOn ℝ 1 (P ∘ euclideanGraphLift χ) S :=
    hPC.comp hg.contDiffOn hmcl
  let β : ℝ≥0 := ⟨1-2/((2*n:ℕ):ℝ),le_trans α.coe_nonneg hαn⟩
  obtain ⟨KD,hKD⟩ := compact_holder_of_morrey_bound (β:=β) hSc
    (show α ≤ β from hαn) hC hCpair
  obtain ⟨L,hL⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero hSconv hSc
  have hfcomp : HolderOnWith (Kf*L^(α:ℝ)) α (f ∘ euclideanGraphLift χ) S := by
    simpa only [mul_one] using hfH.comp hL.holderOnWith hmcl
  exact graphLowerSource_holder_of_C2Holder_first_jet hSc hSconv hα hα1 hχ hη hu hfcomp hKD hχH

theorem localized_C2Holder_graph_lower_source_holder_any_exponent
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
      ∀ {θ : E → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        (∀ x ∈ tsupport θ, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
      ∀ {c : E}, 0 ≤ c 1 → ∀ {r : ℝ}, 0 < r →
        EqOn θ (fun _ => 1) (ball c r ∩ HP) →
      ∀ {Kchi : ℝ≥0}, HolderOnWith Kchi α (fun x : E => deriv (deriv χ) (x 0))
        (closedBall c r ∩ {x : E | 0 ≤ x 1}) →
      ∀ {η : E → ℝ}, ContDiff ℝ 3 η →
      ∀ {f P : E → ℝ}, Continuous f → ContDiffOn ℝ 1 P (closure Ω) →
        IsH01Poisson Ω f P →
      ∀ {Kf : ℝ≥0}, HolderOnWith Kf α f (closure Ω) →
      ∃ K : ℝ≥0, HolderOnWith K α
        (graphLowerSource χ η (f ∘ euclideanGraphLift χ) (P ∘ euclideanGraphLift χ)
          (closedBall c r ∩ {x : E | 0 ≤ x 1}))
        (closedBall c r ∩ {x : E | 0 ≤ x 1}) := by
  obtain ⟨n,hn,han⟩ := exists_even_morrey_exponent hα1
  exact localized_C2Holder_graph_lower_source_holder n hn hα hα1.le han

end PlanarArxiv.SchauderBridge
