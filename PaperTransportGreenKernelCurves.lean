import TransportGreenKernelCurves
import PaperTransportGreenRegularTransport
import TransportCompactKernel
import PaperGeometricGreenBounds
import MatchingCoefficientJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching.C1Algebra MatchingGreen Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform true C1 curves of all centered canonical kernels, including the
diagonal regular part. Pole and spatial motions are differentiated together. -/
theorem canonical_centered_kernel_curves {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {K : Set (Fin n → E)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ K, ∀ i j : Fin n, ∀ x ∈ ball (ξ i) (3*ρ),
    ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      BoundAt (fun t : ℝ => localInteractionKernel hΩ hb hgraph i j (x+t • a,ξ j+t • b)-
        localInteractionKernel hΩ hb hgraph i j (ξ i+t • a,ξ j+t • b)) 0 (C*‖x-ξ i‖) := by
  classical
  have hpair : ∀ i j : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ K,
      ∀ x ∈ ball (ξ i) (3*ρ), ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      BoundAt (fun t : ℝ => localInteractionKernel hΩ hb hgraph i j (x+t • a,ξ j+t • b)-
        localInteractionKernel hΩ hb hgraph i j (ξ i+t • a,ξ j+t • b)) 0 (C*‖x-ξ i‖) := by
    intro i j
    have hc : IsCompact ((fun ξ : Fin n → E => ξ j) '' K) := hK.image (continuous_apply j)
    have hsub : ((fun ξ : Fin n → E => ξ j) '' K) ⊆ Ω := by
      rintro _ ⟨ξ,hξ,rfl⟩
      exact hinside ξ hξ j (mem_ball_self (by positivity))
    obtain ⟨A,hA,hreg⟩ := regularPart_centered_transport_bound hΩ hb hgraph hc hsub hρ
    have hreg' : ∀ ξ ∈ K, ∀ x ∈ ball (ξ i) (3*ρ), ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        BoundAt (fun t : ℝ => regularPartJoint hΩ hb hgraph (x+t • a,ξ j+t • b)-
          regularPartJoint hΩ hb hgraph (ξ i+t • a,ξ j+t • b)) 0 (A*‖x-ξ i‖) := by
      intro ξ hξ x hx a b ha hb'
      obtain ⟨hv,hd,hdB⟩ := hreg (ξ j) ⟨ξ,hξ,rfl⟩ (ξ i) (hinside ξ hξ i) x hx a b ha hb'
      exact boundAt_of_hasDerivAt hd (by simpa only [zero_smul,add_zero] using hv) hdB
    by_cases hij : i=j
    · refine ⟨A,hA,?_⟩
      simpa only [localInteractionKernel,if_pos hij] using hreg'
    · let L : E×E → ℝ := fun z => -Real.log ‖z.1-z.2‖/(2*Real.pi)
      have hL : ∀ ξ ∈ K, ∀ x ∈ closedBall (ξ i) (3*ρ), ContDiffAt ℝ 2 L (x,ξ j) := by
        intro ξ hξ x hx
        have hx4 : x ∈ ball (ξ i) (4*ρ) := by
          have hh := mem_closedBall.mp hx
          apply mem_ball.mpr
          linarith
        have hne : x ≠ ξ j := by
          intro he
          exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hx4
            (he ▸ mem_ball_self (by positivity))
        have hn : ContDiffAt ℝ 2 (fun z : E×E => ‖z.1-z.2‖) (x,ξ j) :=
          (contDiffAt_norm ℝ (sub_ne_zero.mpr hne)).comp (x,ξ j) (contDiffAt_fst.sub contDiffAt_snd)
        exact ((hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).neg.div_const _)
      obtain ⟨B,hB,hlog⟩ := compact_tube_centered_transport hK i j (by positivity : 0<3*ρ) L hL
      refine ⟨A+B,by positivity,?_⟩
      intro ξ hξ x hx a b ha hb'
      obtain ⟨hv,hd,hdB⟩ := hlog ξ hξ x hx a b ha hb'
      have hl := boundAt_of_hasDerivAt hd (by simpa only [zero_smul,add_zero] using hv) hdB
      have hh := boundAt_sub hl (hreg' ξ hξ x hx a b ha hb')
      have he : (fun t : ℝ => localInteractionKernel hΩ hb hgraph i j (x+t • a,ξ j+t • b)-
          localInteractionKernel hΩ hb hgraph i j (ξ i+t • a,ξ j+t • b)) =
          (fun t : ℝ => (L (x+t • a,ξ j+t • b)-L (ξ i+t • a,ξ j+t • b))-
          (regularPartJoint hΩ hb hgraph (x+t • a,ξ j+t • b)-
            regularPartJoint hΩ hb hgraph (ξ i+t • a,ξ j+t • b))) := by
        funext t
        simp only [localInteractionKernel,if_neg hij,canonicalGreen,L]
        ring
      rw [he]
      convert hh using 1
      ring
  choose C hC hbound using hpair
  refine ⟨1+∑i,∑j,C i j,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hC i j).le))),?_⟩
  intro ξ hξ i j x hx a b ha hb'
  have hle : C i j ≤ 1+∑a,∑b,C a b := by
    have h1 : C i j ≤ ∑b,C i b :=
      Finset.single_le_sum (fun b _ => (hC i b).le) (Finset.mem_univ j)
    have h2 : (∑b,C i b) ≤ ∑a,∑b,C a b :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => (hC a b).le)) (Finset.mem_univ i)
    linarith
  exact (hbound i j ξ hξ x hx a b ha hb').mono
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end PlanarArxiv.Construction
