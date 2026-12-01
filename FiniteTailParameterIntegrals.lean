import FiniteTailWeightedParameterIntegral
import FiniteTailBanachKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {H E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weighted_parameter_integral_jets_on
    (N : ℕ) {s : Set H} (hs : IsOpen s) (hc : Convex ℝ s)
    {T : Set ℝ} (hT : MeasurableSet T)
    (F : H → ℝ → E) (w G : ℝ → ℝ)
    (hF : ∀ t ∈ T, ContDiffOn ℝ (N+1) (fun x => F x t) s)
    (hM : ∀ n ≤ N, ∀ x ∈ s, ∀ v,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => F y t) x v) T)
    (hw : ContinuousOn w T)
    (hG : ∀ t ∈ T, 0 ≤ G t)
    (hi : IntegrableOn (fun t => |w t| *G t) T)
    (hb : ∀ n ≤ N+1, ∀ t ∈ T, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => F y t) x‖ ≤ G t) :
    ContDiffOn ℝ N (fun y => ∫ t in T, w t • F y t) s ∧
    ∀ n ≤ N, ∀ x ∈ s,
      (∀ v, IntegrableOn (fun t => w t • iteratedFDeriv ℝ n (fun y => F y t) x v) T ∧
        iteratedFDeriv ℝ n (fun y => ∫ t in T, w t • F y t) x v =
          ∫ t in T, w t • iteratedFDeriv ℝ n (fun y => F y t) x v) ∧
      ‖iteratedFDeriv ℝ n (fun y => ∫ t in T, w t • F y t) x‖ ≤
        ∫ t in T, |w t| *G t := by
  let μ : Measure T := volume.comap Subtype.val
  have hsub := weighted_parameter_integral_jets μ N hs hc
    (fun y t => F y t) (fun t => w t) (fun t => G t)
    (fun t => hF t t.property)
    (fun n hn x hx v => (continuousOn_iff_continuous_domRestrict.mp
      (hM n hn x hx v)).aestronglyMeasurable)
    (continuousOn_iff_continuous_domRestrict.mp hw).aestronglyMeasurable
    (fun t => hG t t.property)
    ((integrableOn_iff_comap_subtypeVal hT).mp hi)
    (fun n hn t x hx => hb n hn t t.property x hx)
  have hfun : (fun y => ∫ t : T, w t • F y t ∂μ) =
      (fun y => ∫ t in T, w t • F y t) := by
    funext y
    exact integral_subtype_comap (μ := volume) hT (fun t => w t • F y t)
  rw [hfun] at hsub
  refine ⟨hsub.1,?_⟩
  intro n hn x hx
  obtain ⟨he,hb'⟩ := hsub.2 n hn x hx
  refine ⟨?_,?_⟩
  · intro v
    refine ⟨(integrableOn_iff_comap_subtypeVal hT).mpr (he v).1,?_⟩
    exact (he v).2.trans (integral_subtype_comap (μ := volume) hT
      (fun t => w t • iteratedFDeriv ℝ n (fun y => F y t) x v))
  · exact hb'.trans_eq (integral_subtype_comap (μ := volume) hT (fun t => |w t| *G t))

end RadialPower

#print axioms RadialPower.weighted_parameter_integral_jets_on
