import RefinedWeightedGreenPole
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalGreenSymmetry
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalWeightedGreenSum {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (a:Fin N→ℝ) (x:E) : ℝ :=
  ∑j,a j*canonicalGreen hΩ hb hg (x,ξ j)

def canonicalWeightedLocalRegularPart {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (a:Fin N→ℝ) (i:Fin N) (x:E) : ℝ :=
  (-a i)*regularPartJoint hΩ hb hg (x,ξ i)+
    ∑j∈Finset.univ.erase i,a j*canonicalGreen hΩ hb hg (x,ξ j)

theorem canonicalWeightedGreenSum_eq_logPole {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (a:Fin N→ℝ) (i:Fin N) :
    canonicalWeightedGreenSum hΩ hb hg ξ a =
      logPolePotential (ξ i) (a i) (canonicalWeightedLocalRegularPart hΩ hb hg ξ a i) := by
  funext x
  have he := Finset.add_sum_erase Finset.univ
    (fun j=>a j*canonicalGreen hΩ hb hg (x,ξ j)) (Finset.mem_univ i)
  unfold canonicalWeightedGreenSum
  rw [←he]
  simp only [canonicalWeightedLocalRegularPart,logPolePotential,canonicalGreen]
  ring

theorem canonicalWeightedLocalRegularPart_harmonic {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ:ℝ} (hρ:0<ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (a:Fin N→ℝ) (i:Fin N) :
    HarmonicOnNhd (canonicalWeightedLocalRegularPart hΩ hb hg ξ a i)
      (ball (ξ i) (4*ρ)) := by
  have hξ (j:Fin N) : ξ j∈Ω := hinside j (mem_ball_self (by positivity))
  apply (((canonical_regular_harmonic hΩ hb hg (hξ i)).mono (hinside i)).const_smul
    (c := -a i)).add
  apply harmonicOnNhd_finset_sum
  intro j hj x hx
  have hji : j≠i := (Finset.mem_erase.mp hj).1
  have hne : x≠ξ j := by
    intro he
    exact Set.disjoint_left.mp (hsep i j hji.symm) hx (he ▸ mem_ball_self (by positivity))
  exact (canonical_green_harmonicAt hΩ hb hg (hξ j) (hinside i hx) hne).const_smul

theorem canonicalWeightedLocalRegularPart_gradient {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (hξ:∀j,ξ j∈Ω) (hinj:Function.Injective ξ)
    (a:Fin N→ℝ) (i:Fin N) :
    DeGiorgi.smoothGradField (canonicalWeightedLocalRegularPart hΩ hb hg ξ a i) (ξ i) =
      (-a i) • DeGiorgi.smoothGradField (fun x=>regularPartJoint hΩ hb hg (x,ξ i)) (ξ i)+
      ∑j∈Finset.univ.erase i,a j •
        DeGiorgi.smoothGradField (fun x=>canonicalGreen hΩ hb hg (x,ξ j)) (ξ i) := by
  have hH : DifferentiableAt ℝ (fun x=>regularPartJoint hΩ hb hg (x,ξ i)) (ξ i) :=
    ((canonical_regular_harmonic hΩ hb hg (hξ i) (ξ i) (hξ i)).1).differentiableAt (by norm_num)
  have hG j (hj:j∈Finset.univ.erase i) :
      DifferentiableAt ℝ (fun x=>canonicalGreen hΩ hb hg (x,ξ j)) (ξ i) :=
    (canonical_green_harmonicAt hΩ hb hg (hξ j) (hξ i)
      (fun he=>(Finset.mem_erase.mp hj).1 (hinj he).symm)).1.differentiableAt (by norm_num)
  simp only [smoothGradField_eq_gradient,gradient]
  unfold canonicalWeightedLocalRegularPart
  rw [fderiv_fun_add (hH.const_mul (-a i))
    (DifferentiableAt.fun_sum (fun j hj=>(hG j hj).const_mul (a j))),
    fderiv_const_mul hH, fderiv_fun_sum (fun j hj=>(hG j hj).const_mul (a j)),map_add,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [fderiv_const_mul (hG j hj),map_smul]

theorem canonicalRobin_smoothGrad_eq_twice_regular {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {x:E} (hx:x∈Ω) :
    DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) x =
      (2:ℝ) • DeGiorgi.smoothGradField (fun y=>regularPartJoint hΩ hb hg (y,x)) x := by
  simp only [smoothGradField_eq_gradient,gradient]
  rw [actual_canonicalRobin_derivative hΩ hb hg hx,map_smul]

end PlanarArxiv.Construction
