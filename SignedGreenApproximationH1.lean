import SignedGreenHarmonicLimit
import ProjectionDifferenceForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform errors of the actual C1 functions and derivatives control their
real Sobolev value and gradient errors, with a domain-only constant. -/
theorem uniform_C1_error_witness_bounds {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) :
    ∃C : ℝ,0<C ∧ ∀ (u v : E → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
      (ε : ℝ),0≤ε →
      (∀x∈Ω,|u x-v x|≤ε ∧ ‖fderiv ℝ u x-fderiv ℝ v x‖≤ε) →
      l2Size Ω (fun x=>u x-v x)≤C*ε ∧
      ‖DeGiorgi.gradLpOfWitness (contDiffWitness hΩ hb hu)-
        DeGiorgi.gradLpOfWitness (contDiffWitness hΩ hb hv)‖≤C*ε := by
  let L := l2Size Ω (fun _ : E=>(1:ℝ))
  have hL : 0≤L := l2Size_nonneg _ _
  have h1 : MemLp (fun _ : E=>(1:ℝ)) 2 (volume.restrict Ω) :=
    continuous_memLp_two_bounded hΩ hb continuous_const
  refine ⟨2*L+1,by positivity,?_⟩
  intro u v hu hv ε hε he
  let wu := contDiffWitness hΩ hb hu
  let wv := contDiffWitness hΩ hb hv
  have hf := l2Size_le_mul (wu.memLp.sub wv.memLp) h1
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx=>by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_one,mul_one] using (he x hx).1)
  have hgpoint (x : E) (hx : x∈Ω) : ‖wu.weakGrad x-wv.weakGrad x‖≤2*ε := by
    calc
      _ ≤ ∑i : Fin 2,‖(wu.weakGrad x-wv.weakGrad x) i‖ := vector_norm_le_sum_components _
      _ ≤ ∑_i : Fin 2,ε := by
        apply Finset.sum_le_sum
        intro i _
        change ‖(fderiv ℝ u x-fderiv ℝ v x) (EuclideanSpace.single i 1)‖≤ε
        have hh := (fderiv ℝ u x-fderiv ℝ v x).le_opNorm (EuclideanSpace.single i 1)
        simpa only [PiLp.norm_single,norm_one,mul_one] using hh.trans
          (mul_le_mul_of_nonneg_right (he x hx).2 (norm_nonneg _))
      _ = 2*ε := by simp
  have hg := l2Size_le_mul (wu.weakGrad_memLp.sub wv.weakGrad_memLp) h1
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx=>by
      simpa only [Pi.sub_apply,norm_one,mul_one] using hgpoint x hx)
  have hgeq : ‖DeGiorgi.gradLpOfWitness wu-DeGiorgi.gradLpOfWitness wv‖=
      l2Size Ω (fun x=>wu.weakGrad x-wv.weakGrad x) := by
    rw [DeGiorgi.gradLpOfWitness,DeGiorgi.gradLpOfWitness,
      ← MemLp.toLp_sub wu.weakGrad_memLp wv.weakGrad_memLp,Lp.norm_toLp]
    rfl
  change l2Size Ω (fun x=>u x-v x)≤ε*L at hf
  change l2Size Ω (fun x=>wu.weakGrad x-wv.weakGrad x)≤(2*ε)*L at hg
  refine ⟨by nlinarith,?_⟩
  change ‖DeGiorgi.gradLpOfWitness wu-DeGiorgi.gradLpOfWitness wv‖≤_
  rw [hgeq]
  nlinarith

/-- Actual C1 uniform approximation produces both convergence hypotheses
needed to identify the harmonic approximation limit with the true replacement. -/
theorem uniform_C1_approximation_H1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {N : E → ℝ} {Ns : ℕ → E → ℝ}
    (hN : ContDiff ℝ 1 N) (hs : ∀n,ContDiff ℝ 1 (Ns n))
    {ε : ℕ → ℝ} (hε : ∀n,0≤ε n) (ht : Tendsto ε atTop (𝓝 0))
    (he : ∀n x,x∈Ω → |Ns n x-N x|≤ε n ∧
      ‖fderiv ℝ (Ns n) x-fderiv ℝ N x‖≤ε n) :
    Tendsto (fun n=>l2Size Ω (fun x=>Ns n x-N x)) atTop (𝓝 0) ∧
      Tendsto (fun n=>‖DeGiorgi.gradLpOfWitness (contDiffWitness hΩ hb (hs n))-
        DeGiorgi.gradLpOfWitness (contDiffWitness hΩ hb hN)‖) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hbound⟩ := uniform_C1_error_witness_bounds hΩ hb
  have hh (n : ℕ) := hbound (Ns n) N (hs n) hN (ε n) (hε n) (he n)
  have hlim : Tendsto (fun n=>C*ε n) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul ht
  exact ⟨squeeze_zero (fun n=>l2Size_nonneg _ _) (fun n=>(hh n).1) hlim,
    squeeze_zero (fun n=>norm_nonneg _) (fun n=>(hh n).2) hlim⟩

end RadialPower.SignedGreen
