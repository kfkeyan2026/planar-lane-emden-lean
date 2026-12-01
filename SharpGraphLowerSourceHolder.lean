import SharpLowerJetSmooth
import SharpLocalizedGraphGradientHolder
import SharpHolderCompactExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff

namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem holderOnWith_of_norm_sub_le {V F : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup F] {S : Set V} {α : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    {f : V → F} (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ C * dist x y ^ (α:ℝ)) :
    HolderOnWith ⟨C,hC⟩ α f S := by
  let B : ℝ≥0 := ⟨C,hC⟩
  intro x hx y hy
  rw [edist_dist,edist_dist,dist_eq_norm]
  calc
    ENNReal.ofReal ‖f x-f y‖ ≤ ENNReal.ofReal (C * dist x y ^ (α:ℝ)) :=
      ENNReal.ofReal_le_ofReal (h x hx y hy)
    _ = (B : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (α:ℝ) := by
      rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
      congr 1
      change ENNReal.ofReal (B:ℝ)=(B:ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal

/-- The expanded lower-order source is Holder from the original Holder
forcing and an actual Holder first derivative. No second derivative of the
solution occurs in this expression. -/
theorem graphLowerSource_holder_of_first_jet {S : Set E} (hS : IsCompact S)
    (hconv : Convex ℝ S) {α Kf KD : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) {η f u : E → ℝ}
    (hη : ContDiff ℝ 3 η) (hu : ContDiffOn ℝ 1 u S)
    (hf : HolderOnWith Kf α f S) (hD : HolderOnWith KD α (fderivWithin ℝ u S) S) :
    ∃ K : ℝ≥0, HolderOnWith K α (graphLowerSource χ η f u S) S := by
  obtain ⟨M,L,hM,hL⟩ := exists_norm_bound_and_holderWith_restrict_of_contDiffOn_isCompact
    hS hconv (hη.of_le (by norm_num)).contDiffOn hα1
  obtain ⟨N,hN⟩ := exists_norm_bound_of_continuousOn_isCompact hS (hf.continuousOn hα)
  have hprod := holderWith_smul_of_norm_le hL hf.holderWith
    (fun x : S => hM x x.2) (fun x : S => hN x x.2)
  obtain ⟨J,hJ⟩ := exists_holderOnWith_firstJet_comp_of_contDiffOn_isCompact
    hS hconv hu hD hα hα1 isOpen_univ (mapsTo_univ _ _)
    (graphLowerJet_contDiff hχ hη).contDiffOn
  refine ⟨M*Kf+N*L+J,?_⟩
  have hh := holderWith_add hprod hJ.holderWith
  exact HolderWith.restrict_iff.mp hh

/-- A genuine Morrey estimate can be lowered to any smaller exponent on
the compact chart patch. -/
theorem compact_holder_of_morrey_bound {F : Type*} [NormedAddCommGroup F]
    {S : Set E} (hS : IsCompact S) {f : E → F} {α β : ℝ≥0} (hab : α ≤ β)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ C*dist x y^(β:ℝ)) :
    ∃ K : ℝ≥0, HolderOnWith K α f S := by
  let D : ℝ≥0 := (ediam S).toNNReal
  refine ⟨⟨C,hC⟩ * D ^ ((β:ℝ)-(α:ℝ)),?_⟩
  apply (holderOnWith_of_norm_sub_le hC hb).of_le (D:=D) _ hab
  intro x hx y hy
  rw [ENNReal.coe_toNNReal hS.isBounded.ediam_ne_top]
  exact edist_le_ediam_of_mem hx hy

/-- The original Poisson equation supplies the first-jet Holder input
internally. The only Holder premise is on the original forcing. The outer
cutoff theta supplies higher weak regularity; eta is the actual PDE cutoff. -/
theorem localized_graph_lower_source_holder (n : ℕ) (hn : 2 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hαn : (α:ℝ) ≤ 1-2/((2*n:ℕ):ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 3 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
      ∀ {θ : E → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        (∀ x ∈ tsupport θ, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
      ∀ {c : E}, 0 ≤ c 1 → ∀ {r : ℝ}, 0 < r →
        EqOn θ (fun _ => 1) (ball c r ∩ HP) →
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
  intro Ω hΩ hb hUD χ hχ hχc hs θ hθ hθc hdom c hc r hr hθone η hη f P hf hPC hP Kf hfH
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
  exact graphLowerSource_holder_of_first_jet hSc hSconv hα hα1 hχ hη hu hfcomp hKD

theorem exists_even_morrey_exponent {α : ℝ≥0} (hα : α < 1) :
    ∃ n : ℕ, 2 ≤ n ∧ (α:ℝ) ≤ 1-2/((2*n:ℕ):ℝ) := by
  have ha : (α:ℝ) < 1 := hα
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2:ℝ) (1/(1-(α:ℝ))))
  have hn2 : (2:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnp : (0:ℝ) < n := by linarith
  have hnb : 1/(1-(α:ℝ)) < n := (le_max_right _ _).trans_lt hn
  have hmul : 1 < (n:ℝ)*(1-(α:ℝ)) := (div_lt_iff₀ (by linarith)).mp hnb
  have hdiv : 1/(n:ℝ) < 1-(α:ℝ) := (div_lt_iff₀ hnp).mpr (by nlinarith)
  refine ⟨n,by exact_mod_cast (show (2:ℝ) ≤ n from hn2.le),?_⟩
  have he : 2/((2*n:ℕ):ℝ)=1/(n:ℝ) := by push_cast; field_simp
  rw [he]
  linarith

theorem localized_graph_lower_source_holder_any_exponent
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 3 χ → HasCompactSupport χ →
        (∀ t, |deriv χ t| ≤ δ) →
      ∀ {θ : E → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        (∀ x ∈ tsupport θ, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
      ∀ {c : E}, 0 ≤ c 1 → ∀ {r : ℝ}, 0 < r →
        EqOn θ (fun _ => 1) (ball c r ∩ HP) →
      ∀ {η : E → ℝ}, ContDiff ℝ 3 η →
      ∀ {f P : E → ℝ}, Continuous f → ContDiffOn ℝ 1 P (closure Ω) →
        IsH01Poisson Ω f P →
      ∀ {Kf : ℝ≥0}, HolderOnWith Kf α f (closure Ω) →
      ∃ K : ℝ≥0, HolderOnWith K α
        (graphLowerSource χ η (f ∘ euclideanGraphLift χ) (P ∘ euclideanGraphLift χ)
          (closedBall c r ∩ {x : E | 0 ≤ x 1}))
        (closedBall c r ∩ {x : E | 0 ≤ x 1}) := by
  obtain ⟨n,hn,han⟩ := exists_even_morrey_exponent hα1
  exact localized_graph_lower_source_holder n hn hα hα1.le han

end RadialPower.SharpSchauder
