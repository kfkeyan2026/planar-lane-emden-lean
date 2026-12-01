import PaperConstructionLiftingGradientMap
import PaperTransportHarmonicTraceLifting
import PaperTransportWeakC2Lifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option warningAsError true

noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen
open scoped NNReal

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace PlanarArxiv.Construction

open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.Transport

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {Ω : Set E} [CompactSpace (closure Ω)]

local instance gradientNormedAddCommGroup :
    NormedAddCommGroup C(closure Ω, E →L[ℝ] ℝ) :=
  ContinuousMap.instNormedAddCommGroup

local instance gradientNorm :
    Norm C(closure Ω, E →L[ℝ] ℝ) :=
  gradientNormedAddCommGroup.toNorm

local instance gradientNormedSpace :
    NormedSpace ℝ C(closure Ω, E →L[ℝ] ℝ) :=
  ContinuousMap.normedSpace

def liftingGradientLinearMap
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    liftingData →ₗ[ℝ] C(closure Ω, E →L[ℝ] ℝ) where
  toFun := liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1
  map_add' := by
    intro f g
    have hu := finite_C2_uniqueDiffOn_closure hΩ hgraph
    have he : EqOn (harmonicLift hΩ hb hgraph (f + g))
        (fun x => harmonicLift hΩ hb hgraph f x + harmonicLift hΩ hb hgraph g x)
        (closure Ω) := by
      intro x hx
      exact congrArg (fun z : C(closure Ω, ℝ) => z ⟨x, hx⟩)
        ((liftingMap hΩ hb hgraph).map_add f g)
    ext x v
    change (fderivWithin ℝ (harmonicLift hΩ hb hgraph (f + g))
      (closure Ω) x) v = _
    rw [fderivWithin_congr' he x.property]
    have hf :=
      ((lifting_closed_spec hΩ hb hgraph hholder hα₀ hα₀1 f).1.differentiableOn
        (by norm_num) x x.property).hasFDerivWithinAt
    have hg :=
      ((lifting_closed_spec hΩ hb hgraph hholder hα₀ hα₀1 g).1.differentiableOn
        (by norm_num) x x.property).hasFDerivWithinAt
    change
      (fderivWithin ℝ
        (harmonicLift hΩ hb hgraph f + harmonicLift hΩ hb hgraph g)
        (closure Ω) x) v = _
    rw [(hf.add hg).fderivWithin (hu x x.property)]
    rfl
  map_smul' := by
    intro c f
    have hu := finite_C2_uniqueDiffOn_closure hΩ hgraph
    have he : EqOn (harmonicLift hΩ hb hgraph (c • f))
        (fun x => c • harmonicLift hΩ hb hgraph f x) (closure Ω) := by
      intro x hx
      exact congrArg (fun z : C(closure Ω, ℝ) => z ⟨x, hx⟩)
        ((liftingMap hΩ hb hgraph).map_smul c f)
    ext x v
    change (fderivWithin ℝ (harmonicLift hΩ hb hgraph (c • f))
      (closure Ω) x) v = _
    rw [fderivWithin_congr' he x.property]
    have hf :=
      ((lifting_closed_spec hΩ hb hgraph hholder hα₀ hα₀1 f).1.differentiableOn
        (by norm_num) x x.property).hasFDerivWithinAt
    change
      (fderivWithin ℝ (c • harmonicLift hΩ hb hgraph f)
        (closure Ω) x) v = _
    rw [(hf.const_smul c).fderivWithin (hu x x.property)]
    rfl

theorem liftingGradientMap_uniform_two_norm
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : liftingData) (M : ℝ), 0 ≤ M →
      (∀ x ∈ closure Ω, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j (f : E → ℝ) x‖ ≤ M) →
      ‖liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 f‖ ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ := weak_two_jet_harmonic_C1_bound hΩ hb hgraph
  refine ⟨C, hC, ?_⟩
  intro f M hM hj
  have hf4 : ContDiff ℝ 4 (f : E → ℝ) := f.property
  have hf2 : ContDiff ℝ 2 (f : E → ℝ) := hf4.of_le (by norm_num)
  obtain ⟨hc, hh, ht⟩ := lifting_closed_spec hΩ hb hgraph hholder hα₀ hα₀1 f
  obtain ⟨hw, htrace, _⟩ :=
    harmonic_smooth_trace_memH01 hΩ hb hgraph
      hc.continuousOn hh hf4 ht
  obtain ⟨_, hpoint⟩ :=
    hbound (f : E → ℝ) hf2
      M hM hj (harmonicLift hΩ hb hgraph f) hw htrace hc.continuousOn
  apply (ContinuousMap.norm_le _ (mul_nonneg hC.le hM)).mpr
  intro x
  change ‖fderivWithin ℝ (harmonicLift hΩ hb hgraph f) (closure Ω) x‖ ≤ C * M
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hpoint x x.property)

variable {P : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def liftingGradientDifferential
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (D : P →ₗ[ℝ] liftingData) :
    P →L[ℝ] C(closure Ω, E →L[ℝ] ℝ) :=
  ((liftingGradientLinearMap hΩ hb hgraph hholder hα₀ hα₀1).comp D).toContinuousLinearMap

theorem hasFDerivAt_liftingGradient_of_two_jet_taylor
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (f : P → liftingData) (D : P →ₗ[ℝ] liftingData) (a : P)
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : P),
      ∀ x ∈ closure Ω, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j
          ((f (a + h) - f a - D h : liftingData) : E → ℝ) x‖ ≤ ε * ‖h‖) :
    HasFDerivAt (fun b => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f b))
      (liftingGradientDifferential hΩ hb hgraph hholder hα₀ hα₀1 D) a := by
  obtain ⟨C, hC, hbound⟩ := liftingGradientMap_uniform_two_norm hΩ hb hgraph hholder hα₀ hα₀1
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have heps : 0 < c / C := div_pos hc hC
  filter_upwards [hT (c / C) heps] with h hh
  have hn := hbound (f (a + h) - f a - D h)
    ((c / C) * ‖h‖) (mul_nonneg heps.le (norm_nonneg h)) hh
  have he :
      liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f (a + h) - f a - D h) =
        liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f (a + h)) -
          liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f a) -
            liftingGradientDifferential hΩ hb hgraph hholder hα₀ hα₀1 D h := by
    change (liftingGradientLinearMap hΩ hb hgraph hholder hα₀ hα₀1)
        (f (a + h) - f a - D h) =
      (liftingGradientLinearMap hΩ hb hgraph hholder hα₀ hα₀1) (f (a + h)) -
        (liftingGradientLinearMap hΩ hb hgraph hholder hα₀ hα₀1) (f a) -
          (liftingGradientLinearMap hΩ hb hgraph hholder hα₀ hα₀1) (D h)
    simp only [map_sub]
  rw [he] at hn
  have hcancel : C * ((c / C) * ‖h‖) = c * ‖h‖ := by
    field_simp [hC.ne']
  exact hn.trans hcancel.le

theorem liftingGradientDifferential_sub_norm
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D Q : P →ₗ[ℝ] liftingData) (M : ℝ), 0 ≤ M →
      (∀ v : P, ∀ x ∈ closure Ω, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j
          ((D v - Q v : liftingData) : E → ℝ) x‖ ≤ M * ‖v‖) →
      ‖liftingGradientDifferential hΩ hb hgraph hholder hα₀ hα₀1 D -
        liftingGradientDifferential hΩ hb hgraph hholder hα₀ hα₀1 Q‖ ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ := liftingGradientMap_uniform_two_norm hΩ hb hgraph hholder hα₀ hα₀1
  refine ⟨C, hC, ?_⟩
  intro D Q M hM hj
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le hM)
  intro v
  change ‖liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (D v) -
    liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (Q v)‖ ≤ (C * M) * ‖v‖
  rw [← liftingGradientMap_sub hΩ hb hgraph hholder hα₀ hα₀1]
  have hn := hbound (D v - Q v) (M * ‖v‖)
    (mul_nonneg hM (norm_nonneg v)) (hj v)
  simpa only [mul_assoc] using hn

end PlanarArxiv.Construction
