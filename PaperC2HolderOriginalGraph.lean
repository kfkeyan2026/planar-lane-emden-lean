import PaperC2HolderActualSource
import SharpGraphWeakHolderAssembly
import SharpPhysicalSupportedPrincipal
import SharpLocalizedOddContinuity
import SharpGraphCutoffOriginalIdentity
import SharpHalfDiskLocalTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff InnerProductSpace
namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Genuine boundary Schauder regularity of the original Poisson
representative in a curved chart. The chart radius and both localization
cutoffs are selected internally. No Holder source for the localized PDE,
second Sobolev derivative, or Schauder solution is an input. -/
theorem original_poisson_small_C2Holder_graph_holder {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → UniqueDiffOn ℝ (closure Ω) →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
        deriv χ 0=0 → (∀ t, |deriv χ t| ≤ δ) →
      ∀ {R : ℝ}, 0 < R →
        (∀ x ∈ ball (0:E) R, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP) →
      ∀ {Kchi : ℝ≥0}, HolderOnWith Kchi α (fun x : E => deriv (deriv χ) (x 0)) (closedBall 0 R) →
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ {f P : E → ℝ},
        Continuous f → ContDiffOn ℝ 1 P (closure Ω) → IsH01Poisson Ω f P →
        EqOn P (fun _ => 0) (frontier Ω) →
      ∀ {Kf : ℝ≥0}, HolderOnWith Kf α f (closure Ω) →
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ z ∈ flatHalfDisk s, ContDiffWithinAt ℝ 2
          ((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm) {z : ℂ | 0 ≤ z.im} z) ∧
        (∀ z ∈ flatHalfDisk s,
          |((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm) z| +
          ‖fderivWithin ℝ ((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} z‖ +
          ‖iteratedFDerivWithin ℝ 2 ((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} z‖ ≤ M) ∧
        (∀ x ∈ flatHalfDisk s, ∀ y ∈ flatHalfDisk s,
          ‖iteratedFDerivWithin ℝ 2 ((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
              {z : ℂ | 0 ≤ z.im} x -
            iteratedFDerivWithin ℝ 2 ((P ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
              {z : ℂ | 0 ≤ z.im} y‖ ≤ M*‖x-y‖^(α:ℝ)) := by
  obtain ⟨δ,hδ,hδ1,hsource⟩ := actual_C2Holder_graph_lower_source_flat_holder hα hα1
  obtain ⟨ε,C,hε,hC,hreg⟩ := compact_graph_weak_holder_regularity hα hα1
  refine ⟨δ,hδ,hδ1,?_⟩
  intro Ω hΩ hb hUD χ hχ hχc hχ0 hsmall R hR hdom Kchi hχH
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨r₀,hr₀,_,hcoeff⟩ := physical_graph_supported_principal hα1 hχ2 hχ0 hε
  let r := min r₀ (min 1 (R/4))
  have hr : 0 < r := lt_min hr₀ (lt_min (by norm_num) (by positivity))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrR : r ≤ R/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a,b,hab,ha,hbcoef⟩ := hcoeff r hr hrr₀
  let θ : ContDiffBump (0:E) := ⟨R/4,R/2,by positivity,by linarith⟩
  let η : ContDiffBump (0:E) := ⟨r/4,r/2,by positivity,by linarith⟩
  have hθs : tsupport (fun x:E=>θ x) ⊆ ball (0:E) R := by
    rw [θ.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [θ]; linarith)
  have hθdom : ∀ x ∈ tsupport (fun x:E=>θ x),
      x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP := fun x hx => hdom x (hθs hx)
  have hθone : EqOn (fun x:E=>θ x) (fun _=>1) (ball (0:E) r ∩ HP) := by
    intro x hx
    apply θ.one_of_mem_closedBall
    exact closedBall_subset_closedBall hrR (ball_subset_closedBall hx.1)
  have hηs : tsupport (fun x:E=>η x) ⊆ closedBall (0:E) (r/2) := by
    rw [η.tsupport_eq]
  have hηR : tsupport (fun x:E=>η x) ⊆ ball (0:E) R :=
    hηs.trans (closedBall_subset_ball (by linarith))
  have hηdom : ∀ x ∈ tsupport (fun x:E=>η x),
      x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HP := fun x hx => hdom x (hηR hx)
  have hχHr : HolderOnWith Kchi α (fun x : E => deriv (deriv χ) (x 0))
      (closedBall (0:E) r ∩ {x : E | 0 ≤ x 1}) :=
    hχH.mono (fun _ hx => closedBall_subset_closedBall (by linarith : r ≤ R) hx.1)
  refine ⟨r/8,by positivity,by linarith,?_⟩
  intro f P hf hPC hP hzero Kf hfH
  obtain ⟨k,_,hk⟩ := hsource hr hr1 hΩ hb hUD hχ hχc hsmall
    θ.contDiff θ.hasCompactSupport hθdom hθone hχHr η.contDiff η.hasCompactSupport hηs hf hPC hP hfH
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ1).continuous
  obtain ⟨hu,hv,wu,wv,_,_,hg,heq⟩ := compact_C2_localized_graph_poisson
    hΩ hb hHP hχ2 hχc η.contDiff η.hasCompactSupport hηdom hf hP
  let wF (i : Fin 2) := (graph_cutoffFlux_components_memW12 hS hχ2 hu wu
    (show ContDiff ℝ 2 (fun x:E=>η x) from η.contDiff) η.hasCompactSupport i).someWitness
  let wFR (i : Fin 2) := (wF i).restrict hHP (subset_univ HP)
  obtain ⟨hG,hEq⟩ := sobolev_forcing_scalar_reduction hHP wv wFR (hg.restrict HP)
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)
  have hodd := (hk wu wv wF).2
  have hsodd := localized_graph_odd_tsupport_subset_closedBall (Ω:=Ω) (χ:=χ) (P:=P) hηs
  have hs3 : tsupport (oddExtension (fun x=>η x * (euclideanGraphLift χ ⁻¹' Ω).indicator
      (P ∘ euclideanGraphLift χ) x)) ⊆ ball (0:E) 3 :=
    hsodd.trans (closedBall_subset_ball (by linarith))
  have hcont := localized_graph_odd_continuous hχ1 η.continuous hPC.continuousOn hzero hηdom
  have hmatchA (x:E) (hx : x ∈ tsupport (oddExtension (fun x=>η x *
      (euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x))) :
      oddReflection (fun z=>a.1 z) (planeComplex x)=graphOddMixedCoefficient (deriv χ) x := by
    apply ha x
    have hh := hsodd hx
    rw [mem_closedBall,dist_zero_right] at hh
    linarith
  have hmatchB (x:E) (hx : x ∈ tsupport (oddExtension (fun x=>η x *
      (euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x))) (hx1:x 1≠0) :
      evenZeroReflection (fun z=>b.1 z) (planeComplex x)=graphOddNormalCoefficient (deriv χ) x := by
    apply hbcoef x _ hx1
    have hh := hsodd hx
    rw [mem_closedBall,dist_zero_right] at hh
    linarith
  obtain ⟨hC2,hbound,hholder⟩ := hreg a b k hab hχ2 hχc hv η.hasCompactSupport.mul_right
    wv hG hEq hs3 hcont.continuousOn hodd hmatchA hmatchB
  have hηone : EqOn (fun x:E=>η x) (fun _=>1) (ball (0:E) (r/4)) :=
    fun x hx => η.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hidentity := localized_graph_odd_original_complex_eqOn hΩ hχ1
    (by positivity : 0<r/4) (by linarith : r/4≤R) hdom hηone hzero
  exact ⟨C*‖k‖,mul_nonneg hC.le (norm_nonneg _),
    halfDisk_local_holder_transfer (by linarith : r/8<r/4) (by linarith : r/8≤2)
      hidentity hC2 hbound hholder⟩

end PlanarArxiv.SchauderBridge
