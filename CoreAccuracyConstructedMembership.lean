import CoreAccuracyCoreBound
import CoreGlobalResidualSource
import TubeUniquenessConstructedMembership

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.CoreAccuracy
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak TransportCorrection ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge LinearBarrier TubeUniqueness CoreGlobal
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every fixed rescaled core radius sees at most the actual exponential
correction size. The same constructed pair has both the global and core
sum bounds; all core balls are placed inside the original domain internally. -/
theorem actual_constructed_global_core_bound {N : ℕ} [NeZero N] {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr Cforce R₀ : ℝ}
    {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hR₀ : 0 < R₀)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P : ℝ,0 < P ∧ ∀p : ℝ,P ≤ p →
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ : Icc k₀ k₁,∀ξ : K,
      let d := A.d (κ,ξ)
      let z := (d.closedU,d.closedV)+(A.a (κ,ξ)).closedPair
      (‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤
        Ccorr*(Real.exp (-(p*concentrationRate κ)))^η) ∧
      corePairNorm R₀ (fun i=>Real.exp (-(p*concentrationRate κ+(d.z i).1))) (ξ : Fin N → E)
        (closedDatumExtension (z.1-d.closedU)) (closedDatumExtension (z.2-d.closedV)) ≤
        Ccorr*(Real.exp (-(p*concentrationRate κ)))^η := by
  obtain ⟨P,hP,hballs⟩ := actual_inner_closed_balls
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) (H:=H) (Cg:=Cg) (Cr:=Cg) (m:=m)
    hk₀ hk hρ hinside hR₀
  refine ⟨P,hP,?_⟩
  intro p hp A κ ξ d z
  have hsize : ‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤
      Ccorr*(Real.exp (-(p*concentrationRate κ)))^η := by
    have hh := actual_correction_closed_pair_sum_bound (A.a (κ,ξ))
    rw [A.hdp,A.hdk] at hh
    simpa only [z,Prod.fst_add,Prod.snd_add,add_sub_cancel_left] using hh
  refine ⟨hsize,?_⟩
  let W := (z.1-d.closedU,z.2-d.closedV)
  have hc : ∀i,closedBall ((ξ : Fin N → E) i)
      (R₀*Real.exp (-(p*concentrationRate κ+(d.z i).1)))⊆closure Ω := by
    intro i
    have hdP : P ≤ d.p := by simpa only [d,A.hdp] using hp
    have hh := (hballs d hdP i).trans subset_closure
    simpa only [d,A.hdp,A.hdk,A.hdx] using hh
  have hn := corePairNorm_le_closed_pair_norm (Nat.pos_of_ne_zero (NeZero.ne N)) R₀
    (fun i=>Real.exp (-(p*concentrationRate κ+(d.z i).1))) (ξ : Fin N → E) W
    (u:=closedDatumExtension W.1) (v:=closedDatumExtension W.2)
    (fun x=>⟨closedDatumExtension_apply _ x x.property,
      closedDatumExtension_apply _ x x.property⟩) hc
  exact hn.trans hsize

end RadialPower.CoreAccuracy
