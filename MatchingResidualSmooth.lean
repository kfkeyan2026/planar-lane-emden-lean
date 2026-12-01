import MatchingJointCoefficientJets
import MatchingConfiguration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped ContDiff BigOperators
namespace RadialPower.Matching
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem matchingResidual_contDiffAt {n : ℕ} (p κ : ℝ)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ} {ξ : Fin n → Plane} {z : Fin n → ℝ×ℝ}
    (hc : ∀ i,ContDiffAt ℝ 1 (shiftedCoefficient p κ) (z i).2)
    (hR : ∀ i,ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ i j,i≠j → ContDiffAt ℝ 1 (fun y : Plane×Plane=>G y.1 y.2) (ξ i,ξ j)) :
    ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>matchingResidual p κ R G w.1 w.2) (ξ,z) := by
  classical
  let x := (ξ,z)
  have hell (i : Fin n) : ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>(w.2 i).1) x :=
    (stateCoordinate (H := Fin n → Plane) i (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contDiffAt
  have ht (i : Fin n) : ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>(w.2 i).2) x :=
    (stateCoordinate (H := Fin n → Plane) i (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffAt
  have hcf (i : Fin n) : ContDiffAt ℝ 1
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>shiftedCoefficient p κ (w.2 i).2) x :=
    (hc i).comp (f := fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>(w.2 i).2)
      (g := shiftedCoefficient p κ) x (ht i)
  have hrr (i : Fin n) : ContDiffAt ℝ 1
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>R (w.1 i)) x :=
    (hR i).comp x ((contDiffAt_apply ℝ Plane i ξ).comp x contDiffAt_fst)
  have hgg (i j : Fin n) (hij : i≠j) : ContDiffAt ℝ 1
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>G (w.1 i) (w.1 j)) x :=
    (hG i j hij).comp x (((contDiffAt_apply ℝ Plane i ξ).comp x contDiffAt_fst).prodMk
      ((contDiffAt_apply ℝ Plane j ξ).comp x contDiffAt_fst))
  have hratio (i j : Fin n) :
      ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        amplitudeU p (κ*p) (p*concentrationRate κ+(w.2 j).1)/
          amplitudeU p (κ*p) (p*concentrationRate κ+(w.2 i).1)) x ∧
      ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        amplitudeV p (κ*p) (p*concentrationRate κ+(w.2 j).1)/
          amplitudeV p (κ*p) (p*concentrationRate κ+(w.2 i).1)) x := by
    constructor
    · simpa only [(actual_amplitude_ratios p (κ*p) (p*concentrationRate κ) _ _).1] using
        (contDiffAt_const.mul ((hell j).sub (hell i))).exp
    · simpa only [(actual_amplitude_ratios p (κ*p) (p*concentrationRate κ) _ _).2] using
        (contDiffAt_const.mul ((hell j).sub (hell i))).exp
  have hm : ContDiffAt ℝ 1
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>matchingSystem p κ R G w.1 w.2) x := by
    apply contDiffAt_pi.mpr
    intro i
    have hL : ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        p*concentrationRate κ+(w.2 i).1) x := contDiffAt_const.add (hell i)
    have hu : ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (matchingSystem p κ R G w.1 w.2 i).1) x :=
      (((contDiffAt_const.add (hcf i).snd.fst).sub ((hcf i).fst.fst.mul hL)).add
      ((contDiffAt_const.mul (hcf i).fst.fst).mul (hrr i))).sub
      (contDiffAt_const.mul (ContDiffAt.sum (fun j hj=>
        (((hratio i j).1.mul (hcf j).fst.fst).mul (hgg i j (Finset.ne_of_mem_erase hj).symm)))))
    have hv : ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>
        (matchingSystem p κ R G w.1 w.2 i).2) x :=
      (((contDiffAt_const.add (hcf i).snd.snd).sub ((hcf i).fst.snd.mul hL)).add
      ((contDiffAt_const.mul (hcf i).fst.snd).mul (hrr i))).sub
      (contDiffAt_const.mul (ContDiffAt.sum (fun j hj=>
        (((hratio i j).2.mul (hcf j).fst.snd).mul (hgg i j (Finset.ne_of_mem_erase hj).symm)))))
    exact hu.prodMk hv
  have hl : ContDiffAt ℝ 1
      (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>leadingMatchingSystem κ R G w.1 w.2) x := by
    apply contDiffAt_pi.mpr
    intro i
    have hΦ := (configurationPhi_contDiffAt hR hG i).comp x contDiffAt_fst
    exact (((contDiffAt_const.sub (contDiffAt_const.mul (hell i))).sub
      (contDiffAt_const.mul (ht i))).add (contDiffAt_const.mul hΦ)).prodMk
      (((contDiffAt_const.sub (contDiffAt_const.mul (hell i))).sub
      (contDiffAt_const.mul (ht i))).add (contDiffAt_const.mul hΦ))
  exact hm.sub hl

end RadialPower.Matching
