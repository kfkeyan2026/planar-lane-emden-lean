import NonlinearBCFComposition
import NonlinearPhysicalSecondDerivative
import LinearFiniteClosedMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

namespace RadialPower.NonlinearFixedPoint

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype ι]

def bcfPositivePower (p : ℝ) (hp : 1 < p) (u : X →ᵇ ℝ) : X →ᵇ ℝ :=
  bcfComposition (fun t : ℝ => (max t 0)^p)
    (ProjectedLinear.max_rpow_contDiff_one hp).continuous u

def bcfPowerCoefficient (p : ℝ) (hp : 1 < p) (u : X →ᵇ ℝ) : X →ᵇ ℝ :=
  bcfComposition (deriv (fun t : ℝ => (max t 0)^p))
    ((ProjectedLinear.max_rpow_contDiff_one hp).continuous_deriv (le_refl 1)) u

theorem bcfPowerCoefficient_apply (p : ℝ) (hp : 1 < p) (u : X →ᵇ ℝ) (x : X) :
    bcfPowerCoefficient p hp u x = p*(max (u x) 0)^(p-1) :=
  Residual.deriv_positive_part_power hp (u x)

def bcfFiniteSource (Q : ι → X →ᵇ ℝ) : (ι → ℝ) →L[ℝ] (X →ᵇ ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (Q i)

omit [CompactSpace X] in
theorem bcfFiniteSource_apply (Q : ι → X →ᵇ ℝ) (c : ι → ℝ) :
    bcfFiniteSource Q c = ∑ i, c i • Q i := by
  simp [bcfFiniteSource]

def bcfFiniteMoment (I : (X →ᵇ ℝ) →L[ℝ] ℝ) (Q : ι → X →ᵇ ℝ) :
    ((X →ᵇ ℝ) × (X →ᵇ ℝ)) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => I.comp ((ContinuousLinearMap.mul ℝ (X →ᵇ ℝ) (Q i)).comp
    (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)))

omit [CompactSpace X] [Fintype ι] in
theorem bcfFiniteMoment_apply (I : (X →ᵇ ℝ) →L[ℝ] ℝ) (Q : ι → X →ᵇ ℝ)
    (a : (X →ᵇ ℝ) × (X →ᵇ ℝ)) (i : ι) :
    bcfFiniteMoment I Q a i = I (Q i * (a.1+a.2)) := rfl

/-- The total unknown is a=B+w. The first component is the original positive-power
Dirichlet fixed-point equation, and the second is the prescribed zero moment of w. -/
def bcfAugmentedMap (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (B : (X →ᵇ ℝ) × (X →ᵇ ℝ)) (Q : ι → X →ᵇ ℝ)
    (z : ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) :
    ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ) :=
  ((z.1.1-G (bcfPositivePower p hp z.1.2+bcfFiniteSource Q z.2),
    z.1.2-G (bcfPositivePower q hq z.1.1+bcfFiniteSource Q z.2)),
    bcfFiniteMoment I Q (z.1-B))

/-- Joint C1 is proved in the actual supremum-norm spaces, including changing
background and testing weights, before any application to a solution branch. -/
theorem bcfAugmentedMap_contDiff (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ) :
    ContDiff ℝ 1 (fun t : (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → X →ᵇ ℝ)) ×
        (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) =>
      bcfAugmentedMap p q hp hq G I t.1.1 t.1.2 t.2) := by
  have hsource : ContDiff ℝ 1 (fun t : (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → X →ᵇ ℝ)) ×
      (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) => bcfFiniteSource t.1.2 t.2.2) := by
    simp only [bcfFiniteSource_apply]
    fun_prop
  have hpw : ContDiff ℝ 1 (bcfPositivePower (X := X) p hp) :=
    max_rpow_bcfComposition_contDiff_one hp
  have hqw : ContDiff ℝ 1 (bcfPositivePower (X := X) q hq) :=
    max_rpow_bcfComposition_contDiff_one hq
  apply ContDiff.prodMk
  · apply ContDiff.prodMk
    · exact contDiff_snd.fst.fst.sub
        (G.contDiff.comp ((hpw.comp contDiff_snd.fst.snd).add hsource))
    · exact contDiff_snd.fst.snd.sub
        (G.contDiff.comp ((hqw.comp contDiff_snd.fst.fst).add hsource))
  · apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 1 (fun t : (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → X →ᵇ ℝ)) ×
        (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) => I (t.1.2 i *
      ((t.2.1.1-t.1.1.1)+(t.2.1.2-t.1.1.2))))
    apply I.contDiff.comp
    fun_prop

end RadialPower.NonlinearFixedPoint
