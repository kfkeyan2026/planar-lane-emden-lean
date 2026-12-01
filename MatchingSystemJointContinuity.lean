import LinearMatchedCellContinuity
import FiniteExpansionFiniteCoefficientSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology BigOperators
namespace RadialPower.Matching
open ProjectionCell ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Joint continuity of the literal matching equations, including kappa.
All finite coefficients and amplitudes are the actual constructed ones. -/
theorem _root_.RadialPower.ExpansionParameterInterval.uniform_matchingSystem_continuous
    {k₀ k₁ m l u E : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P : ℝ, 0 < P ∧ ∀ p : ℝ, P ≤ p →
      ∀ (T : Type*) [TopologicalSpace T] (n : ℕ)
      (κ : T → ℝ) (ξ : T → Fin n → Plane) (z : T → Fin n → ℝ×ℝ)
      (R : Plane → ℝ) (G : Plane → Plane → ℝ),
      Continuous κ → Continuous z →
      (∀ t, κ t ∈ Icc k₀ k₁) → (∀ t j, |(z t j).2| ≤ E) →
      (∀ i, Continuous (fun t=>R (ξ t i))) →
      (∀ i j, i≠j → Continuous (fun t=>G (ξ t i) (ξ t j))) →
      Continuous (fun t=>matchingSystem p (κ t) R G (ξ t) (z t)) := by
  obtain ⟨P₀,hP₀,hcoeff⟩ := hJ.uniform_coefficient_fixed_order_smooth_p hk₀ 0
  obtain ⟨P₁,hP₁,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hpP T _ n κ ξ z R G hκc hzc hκI hz hRc hGc
  have hp0 : 0 < p := hP₀.trans_le ((le_max_left _ _).trans hpP)
  have hs (t:T) (j:Fin n) := hshift p (κ t) (z t j).2
    ((le_max_right _ _).trans hpP) (hκI t) (hz t j)
  have hκpos (t:T) : 0 < κ t := hk₀.trans_le (hκI t).1
  have hreg (t:T) (j:Fin n) := hcoeff p (κ t)
    (massRatioParameter globalSolution (κ t)+(z t j).2/p)
    ((le_max_left _ _).trans hpP) (hκI t) (hs t j)
  have hcc (j:Fin n) : Continuous (fun t=>shiftedCoefficient p (κ t) (z t j).2) := by
    have hsc : Continuous (fun t=>massRatioParameter globalSolution (κ t)+(z t j).2/p) := by
      have hm : Continuous (fun t=>massRatioParameter globalSolution (κ t)) :=
        continuous_iff_continuousAt.mpr (fun t=>
          (massRatioParameter_continuousAt globalSolution (hκpos t)).comp hκc.continuousAt)
      exact hm.add ((((continuous_apply j).comp hzc).snd).div_const p)
    have hc : Continuous (fun t:T=>((p,κ t),massRatioParameter globalSolution (κ t)+(z t j).2/p)) :=
      (continuous_const.prodMk hκc).prodMk hsc
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp (f := fun t:T=>((p,κ t),massRatioParameter globalSolution (κ t)+(z t j).2/p))
      (x:=t) (hreg t j).2.2.continuousAt hc.continuousAt
  let L := fun t j=>p*concentrationRate (κ t)+(z t j).1
  have hLc (j:Fin n) : Continuous (fun t=>L t j) := by
    have hrate : Continuous (fun t=>concentrationRate (κ t)) :=
      hκc.div (continuous_const.mul (continuous_const.add hκc)) (fun t=>by
        have := hκpos t
        positivity)
    exact (continuous_const.mul hrate).add (((continuous_apply j).comp hzc).fst)
  have hAc (j:Fin n) : Continuous (fun t=>amplitudeU p (κ t*p) (L t j)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (amplitude_pair_continuousAt continuousAt_const
      (hκc.mul_const p).continuousAt (hLc j).continuousAt (hreg t j).1 (hreg t j).2.1).1
  have hBc (j:Fin n) : Continuous (fun t=>amplitudeV p (κ t*p) (L t j)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (amplitude_pair_continuousAt continuousAt_const
      (hκc.mul_const p).continuousAt (hLc j).continuousAt (hreg t j).1 (hreg t j).2.1).2
  apply continuous_pi
  intro i
  have hsumU : Continuous (fun t=>∑j∈Finset.univ.erase i,
      (amplitudeU p (κ t*p) (L t j)/amplitudeU p (κ t*p) (L t i))*
        (shiftedCoefficient p (κ t) (z t j).2).1.1*G (ξ t i) (ξ t j)) := by
    apply continuous_finsetSum
    intro j hj
    exact (((hAc j).div (hAc i) (fun _=>Real.exp_ne_zero _)).mul (hcc j).fst.fst).mul
      (hGc i j (Finset.mem_erase.mp hj).1.symm)
  have hsumV : Continuous (fun t=>∑j∈Finset.univ.erase i,
      (amplitudeV p (κ t*p) (L t j)/amplitudeV p (κ t*p) (L t i))*
        (shiftedCoefficient p (κ t) (z t j).2).1.2*G (ξ t i) (ξ t j)) := by
    apply continuous_finsetSum
    intro j hj
    exact (((hBc j).div (hBc i) (fun _=>Real.exp_ne_zero _)).mul (hcc j).fst.snd).mul
      (hGc i j (Finset.mem_erase.mp hj).1.symm)
  exact ((((hκc.mul_const p).add (hcc i).snd.fst).sub
      ((hcc i).fst.fst.mul (hLc i))).add
      (((hcc i).fst.fst.const_mul (2*Real.pi)).mul (hRc i))).sub
      (hsumU.const_mul (2*Real.pi)) |>.prodMk
    (((continuous_const.add (hcc i).snd.snd).sub
      ((hcc i).fst.snd.mul (hLc i))).add
      (((hcc i).fst.snd.const_mul (2*Real.pi)).mul (hRc i)) |>.sub
      (hsumV.const_mul (2*Real.pi)))

end RadialPower.Matching
