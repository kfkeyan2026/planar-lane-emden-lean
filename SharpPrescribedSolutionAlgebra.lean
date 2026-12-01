import SharpEquationBridge
import SignedGreenPoissonAddition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionWeak SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι:Type*} [Fintype ι] {Ω:Set E} {a b:E→ℝ} {q:ι→E→ℝ}
  {f g u v f' g' u' v':E→ℝ} {c r c' r':ι→ℝ}

/-- The moments are genuinely integrable because all original representatives
and tests are continuous on a bounded domain closure. -/
theorem ContinuousPrescribedCoupledSolution.moment_integrable
    (hb:Bornology.IsBounded Ω) (hq:∀i,ContinuousOn (q i) (closure Ω))
    (h:ContinuousPrescribedCoupledSolution Ω a b q f g u v c r) (i:ι):
    IntegrableOn (fun x=>q i x*(u x+v x)) Ω:=
  (((hq i).mul (h.hu.add h.hv)).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem ContinuousPrescribedCoupledSolution.add (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hq:∀i,ContinuousOn (q i) (closure Ω))
    (h:ContinuousPrescribedCoupledSolution Ω a b q f g u v c r)
    (h':ContinuousPrescribedCoupledSolution Ω a b q f' g' u' v' c' r'):
    ContinuousPrescribedCoupledSolution Ω a b q (f+f') (g+g') (u+u') (v+v') (c+c') (r+r'):=by
  refine ⟨h.hu.add h'.hu,h.hv.add h'.hv,?_,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ (isH01Poisson_add hΩ h.hPu h'.hPu)
    intro x _
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  · apply isH01Poisson_source_congr hΩ (isH01Poisson_add hΩ h.hPv h'.hPv)
    intro x _
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  · intro i
    have he:(fun x=>q i x*((u+u') x+(v+v') x))=
        (fun x=>q i x*(u x+v x)+q i x*(u' x+v' x)):=by funext x; simp only [Pi.add_apply]; ring
    rw [he,integral_add (h.moment_integrable hb hq i) (h'.moment_integrable hb hq i),h.horth,h'.horth]
    rfl

theorem ContinuousPrescribedCoupledSolution.neg (hΩ:IsOpen Ω)
    (h:ContinuousPrescribedCoupledSolution Ω a b q f g u v c r):
    ContinuousPrescribedCoupledSolution Ω a b q (-f) (-g) (-u) (-v) (-c) (-r):=by
  refine ⟨h.hu.neg,h.hv.neg,?_,?_,?_⟩
  · have hp:=isH01Poisson_smul hΩ h.hPu (-1)
    have he:(fun x=> (-1:ℝ)*u x)=(-u):=by funext x; simp
    rw [he] at hp
    apply isH01Poisson_source_congr hΩ hp
    intro x _
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    ring
  · have hp:=isH01Poisson_smul hΩ h.hPv (-1)
    have he:(fun x=> (-1:ℝ)*v x)=(-v):=by funext x; simp
    rw [he] at hp
    apply isH01Poisson_source_congr hΩ hp
    intro x _
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    ring
  · intro i
    have he:(fun x=>q i x*((-u) x+(-v) x))=(fun x=>-(q i x*(u x+v x))):=by
      funext x; simp only [Pi.neg_apply]; ring
    rw [he,integral_neg,h.horth]
    rfl

theorem ContinuousPrescribedCoupledSolution.sub (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hq:∀i,ContinuousOn (q i) (closure Ω))
    (h:ContinuousPrescribedCoupledSolution Ω a b q f g u v c r)
    (h':ContinuousPrescribedCoupledSolution Ω a b q f' g' u' v' c' r'):
    ContinuousPrescribedCoupledSolution Ω a b q (f-f') (g-g') (u-u') (v-v') (c-c') (r-r'):=by
  simpa only [sub_eq_add_neg] using h.add hΩ hb hq (h'.neg hΩ)

end RadialPower.ProjectedLinear
