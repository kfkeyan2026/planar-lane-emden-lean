import PaperConstructionMatching
import ReducedInteractionAlgebra
import PaperReducedCanonicalGreenPole
import ReducedSymmetricDiagonalDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalInteractionEnergy {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ξ:Fin N→E) : ℝ :=
  interactionEnergy (canonicalRobin hΩ hb hg) (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ

/-- This is the genuine spatial gradient of the full manuscript energy
along a varying center, rather than a separately specified vector formula. -/
def canonicalInteractionGradient {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (i:Fin N) : E :=
  DeGiorgi.smoothGradField (fun x=>canonicalInteractionEnergy hΩ hb hg (Function.update ξ i x)) (ξ i)

theorem canonical_interaction_gradient_of_symmetry {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (hHsym:∀x∈Ω,∀y∈Ω,regularPartJoint hΩ hb hg (x,y)=regularPartJoint hΩ hb hg (y,x))
    (hGsym:∀x∈Ω,∀y∈Ω,canonicalGreen hΩ hb hg (x,y)=canonicalGreen hΩ hb hg (y,x))
    (ξ:Fin N→E) (hξ:∀j,ξ j∈Ω) (hinj:Function.Injective ξ) (i:Fin N) :
    canonicalInteractionGradient hΩ hb hg ξ i=
      (-2:ℝ) • DeGiorgi.smoothGradField (canonicalLocalRegularPart hΩ hb hg ξ i) (ξ i) := by
  classical
  let H:E→ℝ:=fun x=>regularPartJoint hΩ hb hg (x,ξ i)
  let S:E→ℝ:=fun x=>∑j∈Finset.univ.erase i,canonicalGreen hΩ hb hg (x,ξ j)
  let R:=canonicalRobin hΩ hb hg
  let F:E→ℝ:=fun x=>canonicalInteractionEnergy hΩ hb hg (Function.update ξ i x)
  let C:ℝ:=∑j∈Finset.univ.erase i,
    (Matching.configurationPhi R (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ j+
      canonicalGreen hΩ hb hg (ξ j,ξ i))
  have hR:ContDiffAt ℝ 1 R (ξ i):=
    ((canonicalRobin_contDiffOn_one hΩ hb hg) (ξ i) (hξ i)).contDiffAt (hΩ.mem_nhds (hξ i))
  have hH:ContDiffAt ℝ 1 H (ξ i):=
    ((canonical_regular_harmonic hΩ hb hg (hξ i) (ξ i) (hξ i)).1.of_le (by norm_num))
  have hS:ContDiffAt ℝ 1 S (ξ i):=by
    apply ContDiffAt.sum
    intro j hj
    have hij:ξ i≠ξ j:=fun he=>(Finset.mem_erase.mp hj).1 (hinj he).symm
    exact (canonical_green_harmonicAt hΩ hb hg (hξ j) (hξ i) hij).1.of_le (by norm_num)
  have hRder:fderiv ℝ R (ξ i)=(2:ℝ) • fderiv ℝ H (ξ i):=
    reduced_symmetric_diagonal_derivative hΩ (regularPartJoint_contDiffOn_one hΩ hb hg) hHsym (hξ i)
  have he:F =ᶠ[𝓝 (ξ i)] (fun x=>R x-2*S x+C):=by
    filter_upwards [hΩ.mem_nhds (hξ i)] with x hx
    dsimp only [F,canonicalInteractionEnergy]
    rw [interactionEnergy_update]
    have hs:(∑j∈Finset.univ.erase i,canonicalGreen hΩ hb hg (ξ j,x))=S x:=by
      apply Finset.sum_congr rfl
      intro j _
      exact hGsym (ξ j) (hξ j) x hx
    rw [hs]
    change R x-S x-S x+C=R x-2*S x+C
    ring
  have hd:fderiv ℝ F (ξ i)=(-2:ℝ) •
      fderiv ℝ (canonicalLocalRegularPart hΩ hb hg ξ i) (ξ i):=by
    rw [he.fderiv_eq]
    have hrd:=hR.differentiableAt (by norm_num)
    have hsd:=hS.differentiableAt (by norm_num)
    have hhd:=hH.differentiableAt (by norm_num)
    rw [fderiv_add_const]
    erw [fderiv_sub hrd (hsd.const_mul 2),fderiv_const_mul hsd,hRder]
    change (2:ℝ) • fderiv ℝ H (ξ i)-2 • fderiv ℝ S (ξ i)=
      (-2:ℝ) • fderiv ℝ (fun x=>-H x+S x) (ξ i)
    erw [fderiv_add hhd.neg hsd,fderiv_neg]
    module
  ext j
  change fderiv ℝ F (ξ i) (EuclideanSpace.single j 1)=_
  rw [hd]
  rfl

end PlanarArxiv.Construction
