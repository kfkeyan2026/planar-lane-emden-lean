import MatchingExchangeMatchingAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.Multicore

/-- The finite Green row at the actual center, after normalizing the
cross-core masses with their own amplitudes, yields the literal matching
component with the same coefficients and the same centers. -/
theorem finite_matching_residual_estimate {ι:Type*} [DecidableEq ι]
    (F:Finset ι) (i:ι) (q s a L c R:ℝ)
    (J ratio target error:ι→ℝ) (e E:ℝ)
    (hrow:q+s=J i+∑j∈F.erase i,ratio j*J j+e)
    (hself:|J i-(a*L-c+s-2*Real.pi*a*R)|≤E)
    (hother:∀j∈F.erase i,|J j-target j|≤error j) :
    |q+c-a*L+2*Real.pi*a*R-∑j∈F.erase i,ratio j*target j|≤
      E+(∑j∈F.erase i,|ratio j| *error j)+|e| := by
  have he:q+c-a*L+2*Real.pi*a*R-∑j∈F.erase i,ratio j*target j=
      (J i-(a*L-c+s-2*Real.pi*a*R))+
        (∑j∈F.erase i,ratio j*(J j-target j))+e:=by
    simp only [mul_sub,Finset.sum_sub_distrib]
    linarith only [hrow]
  rw [he]
  have hsum:|∑j∈F.erase i,ratio j*(J j-target j)|≤∑j∈F.erase i,|ratio j| *error j:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hother j hj) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hself hsum)) le_rfl)

theorem matching_component_of_green_row {n:ℕ} (i:Fin n)
    (q s:ℝ) (A L a c:Fin n→ℝ) (R:EuclideanSpace ℝ (Fin 2)→ℝ)
    (G:EuclideanSpace ℝ (Fin 2)→EuclideanSpace ℝ (Fin 2)→ℝ)
    (ξ:Fin n→EuclideanSpace ℝ (Fin 2)) (J error:Fin n→ℝ) (e E:ℝ)
    (hrow:q+s=J i+∑j∈Finset.univ.erase i,(A j/A i)*J j+e)
    (hself:|J i-(a i*L i-c i+s-2*Real.pi*a i*R (ξ i))|≤E)
    (hother:∀j∈Finset.univ.erase i,|J j-2*Real.pi*a j*G (ξ i) (ξ j)|≤error j) :
    |RadialPower.MatchingExchange.coefficientMatchingComponent q A L a c R G ξ i|≤
      E+(∑j∈Finset.univ.erase i,|A j/A i| *error j)+|e| := by
  have hh:=finite_matching_residual_estimate Finset.univ i q s (a i) (L i) (c i) (R (ξ i))
    J (fun j=>A j/A i) (fun j=>2*Real.pi*a j*G (ξ i) (ξ j)) error e E hrow hself hother
  have hsum:(∑j∈Finset.univ.erase i,(A j/A i)*(2*Real.pi*a j*G (ξ i) (ξ j)))=
      2*Real.pi*∑j∈Finset.univ.erase i,(A j/A i)*a j*G (ξ i) (ξ j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [hsum,RadialPower.MatchingExchange.coefficientMatchingComponent] using hh

end PlanarArxiv.Multicore
