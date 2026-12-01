import FiniteExpansionMixedCoefficient
import FiniteExpansionRatioIdentification
import FiniteExpansionCoefficientIdentification
import FinitePowerExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem same_positive_germ_same_value {f g : ℝ → E}
    (hf : ContinuousWithinAt f (Ici 0) 0)
    (hg : ContinuousWithinAt g (Ici 0) 0)
    (he : f =ᶠ[𝓝[Ioi 0] 0] g) : f 0=g 0 := by
  have hmono : Ioi (0:ℝ) ⊆ Ici 0 := fun x hx => le_of_lt (show 0 < x from hx)
  exact tendsto_nhds_unique (hf.mono hmono).tendsto
    ((hg.mono hmono).tendsto.congr' he.symm)

theorem same_positive_germ_same_right_derivative {f g : ℝ → E} {f' g' : E}
    (hf : HasDerivWithinAt f f' (Ici 0) 0)
    (hg : HasDerivWithinAt g g' (Ici 0) 0)
    (he : f =ᶠ[𝓝[Ioi 0] 0] g) : f'=g' := by
  have hzero : f 0=g 0 := same_positive_germ_same_value
    hf.continuousWithinAt hg.continuousWithinAt he
  have hei : f =ᶠ[𝓝[Ici 0] 0] g := by
    rw [← Ioi_insert,nhdsWithin_insert]
    exact Filter.eventually_sup.mpr ⟨by simpa,he⟩
  exact (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hf
    (hg.congr_of_eventuallyEq hei hzero)

theorem shifted_even_sqrt_hasDerivWithinAt {F : ℝ×ℝ → E}
    (hf : ContDiffAt ℝ 4 F 0)
    (he : (fun z : ℝ×ℝ => F (-z.1,z.2)) =ᶠ[𝓝 0] F) :
    ∀ᶠ τ in 𝓝 (0:ℝ), HasDerivWithinAt (fun ρ => F (Real.sqrt ρ,τ))
      ((1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,τ)) 0) (Ici 0) 0 := by
  have ht : Tendsto (fun τ : ℝ => ((0:ℝ),τ)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually (hf.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr he)] with τ hτ heτ
  have hc : ContDiffAt ℝ 4 (fun t => F (t,τ)) 0 := hτ.comp
    (f := fun t : ℝ => (t,τ)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hline : Tendsto (fun t : ℝ => (t,τ)) (𝓝 0) (𝓝 (0,τ)) :=
    continuousAt_id.prodMk continuousAt_const
  exact locally_even_sqrt_hasDerivWithinAt hc (hline.eventually heτ)

end RadialPower

#print axioms RadialPower.same_positive_germ_same_right_derivative
#print axioms RadialPower.shifted_even_sqrt_hasDerivWithinAt
