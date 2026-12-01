import PaperC2SmallSlope
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
import DifferentialGeometry.Analysis.Schauder.Holder.Localization
import Mathlib.Topology.MetricSpace.HolderNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.BoundaryGeometry
open DifferentialGeometry.Analysis.Schauder

/-- A genuine local Holder bound at the specified point, for the same
function on an ordinary open-neighborhood germ. -/
def HolderGerm (α : ℝ≥0) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ S ∈ 𝓝 c, ∃ K : ℝ≥0, HolderOnWith K α f S

namespace HolderGerm
variable {α : ℝ≥0} {f g : ℝ → ℝ} {c : ℝ}

theorem of_eventuallyEq (hf : HolderGerm α f c) (he : g =ᶠ[𝓝 c] f) :
    HolderGerm α g c := by
  obtain ⟨S,hS,K,hK⟩ := hf
  refine ⟨S ∩ {x | g x=f x},inter_mem hS he,K,?_⟩
  intro x hx y hy
  have hx' : g x=f x := hx.2
  have hy' : g y=f y := hy.2
  rw [hx',hy']
  exact hK x hx.1 y hy.1

theorem exists_closedBall (hf : HolderGerm α f c) :
    ∃ r > 0, ∃ K : ℝ≥0, HolderOnWith K α f (closedBall c r) := by
  obtain ⟨S,hS,K,hK⟩ := hf
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r/2,by positivity,K,hK.mono ?_⟩
  intro x hx
  exact hball (lt_of_le_of_lt hx (half_lt_self hr))

theorem of_contDiffAt (hα : α ≤ 1) (hf : ContDiffAt ℝ 1 f c) :
    HolderGerm α f c := by
  obtain ⟨K,S,hS,hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨C,hC⟩ := HolderOnWith.exists_holderOnWith_of_le
    (show ∃ C, HolderOnWith C 1 f (ball c r) from
      ⟨K,(hK.mono hball).holderOnWith⟩) hα (isBounded_ball)
  exact ⟨ball c r,ball_mem_nhds _ hr,C,hC⟩

/-- Holder regularity is preserved under a genuine local C1 change of
parameter, with exactly the same Holder exponent. -/
theorem comp_contDiffAt (hf : HolderGerm α f (g c)) (hg : ContDiffAt ℝ 1 g c) :
    HolderGerm α (f ∘ g) c := by
  obtain ⟨S,hS,K,hK⟩ := hf
  obtain ⟨L,T,hT,hL⟩ := hg.exists_lipschitzOnWith
  let U := T ∩ g ⁻¹' S
  have hU : U ∈ 𝓝 c := inter_mem hT (hg.continuousAt.preimage_mem_nhds hS)
  have hh := hK.comp ((hL.mono inter_subset_left).holderOnWith)
    (show MapsTo g U S from fun _ hx => hx.2)
  exact ⟨U,hU,K*L^(α : ℝ),by simpa only [mul_one] using hh⟩

theorem mul (hα : 0 < α) (hf : HolderGerm α f c) (hg : HolderGerm α g c) :
    HolderGerm α (fun x => f x*g x) c := by
  obtain ⟨S,hS,K,hK⟩ := hf
  obtain ⟨T,hT,L,hL⟩ := hg
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hT)
  let U := closedBall c (r/2)
  have hU : U ⊆ S ∩ T := fun x hx => hball (lt_of_le_of_lt hx (half_lt_self hr))
  have hfU := hK.mono (hU.trans inter_subset_left)
  have hgU := hL.mono (hU.trans inter_subset_right)
  obtain ⟨M,hM⟩ := exists_norm_bound_of_continuousOn_isCompact (isCompact_closedBall c (r/2))
    (hfU.continuousOn hα)
  obtain ⟨N,hN⟩ := exists_norm_bound_of_continuousOn_isCompact (isCompact_closedBall c (r/2))
    (hgU.continuousOn hα)
  have hp := holderWith_smul_of_norm_le hfU.holderWith hgU.holderWith
    (fun x : U => hM x x.2) (fun x : U => hN x x.2)
  refine ⟨U,closedBall_mem_nhds _ (half_pos hr),M*L+N*K,?_⟩
  apply HolderWith.restrict_iff.mp
  convert! hp using 1

/-- The original second-derivative Holder germ passes unchanged through a
cutoff which is identically one near the distinguished point. -/
theorem second_deriv_congr (hf : HolderGerm α (deriv (deriv f)) c)
    (he : g =ᶠ[𝓝 c] f) : HolderGerm α (deriv (deriv g)) c :=
  hf.of_eventuallyEq he.deriv.deriv

end HolderGerm
end PlanarArxiv.BoundaryGeometry
