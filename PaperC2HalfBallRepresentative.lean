import LinearHigherWitnessOperations
import ProjectionHalfPlaneMorrey
import ProjectionClassicalHalfBall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff

namespace RadialPower.ProjectedLinear

open ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The representatives are continuous on the ambient space and agree with the
original function and weak gradient a.e. on the open half-ball. On the closed
half-ball, the gradient representative gives the within derivative, including
on the flat and spherical boundaries. -/
theorem secondWitnessAtExponent_closedHalfBall_representative
    {u : E → ℝ} {p r : ℝ} {c : E}
    (hp : 2 < p) (hc : 0 ≤ c 1) (hr : 0 < r)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    (hw : SecondWitnessAtExponent (ENNReal.ofReal p) w) :
    ∃ (v : E → ℝ) (G : E → E),
      Continuous v ∧ Continuous G ∧
      (v =ᵐ[volume.restrict (ball c r ∩ UpperHalfPlane)] u) ∧
      (G =ᵐ[volume.restrict (ball c r ∩ UpperHalfPlane)] w.weakGrad) ∧
      ContDiffOn ℝ 1 v (closedBall c r ∩ {x : E | 0 ≤ x 1}) ∧
      ∀ x ∈ closedBall c r ∩ {x : E | 0 ≤ x 1},
        HasFDerivWithinAt v (innerSL ℝ (G x))
          (closedBall c r ∩ {x : E | 0 ≤ x 1}) x := by
  classical
  let Ω : Set E := ball c r ∩ UpperHalfPlane
  obtain ⟨hopen, hconv, hclosure, _⟩ := halfBall_geometry hc hr
  change IsOpen Ω at hopen
  change Convex ℝ Ω at hconv
  change closure Ω = closedBall c r ∩ {x : E | 0 ≤ x 1} at hclosure
  have hR : 0 < 4 * r := by positivity
  have hscale : 4 * r / 4 = r := by ring
  obtain ⟨CH, CS, hCH, hCS, hMorrey⟩ :=
    halfPlane_morrey_representative_uniform hp (x₀ := c) hR
  let wp := witnessAtExponent w hw.1
  obtain ⟨v, hv, hv_ae, _, _⟩ := hMorrey wp
  have hvΩ : v =ᵐ[volume.restrict Ω] u := by
    simpa only [hscale, Ω] using hv_ae
  have hcomponent (i : Fin 2) :
      ∃ g : E → ℝ, Continuous g ∧
        (g =ᵐ[volume.restrict Ω] fun x => w.weakGrad x i) := by
    obtain ⟨wd, hwd⟩ := hw.2 i
    obtain ⟨g, hg, hg_ae, _, _⟩ := hMorrey (witnessAtExponent wd hwd)
    refine ⟨g, hg, ?_⟩
    simpa only [hscale, Ω] using hg_ae
  choose g hg hg_ae using hcomponent
  let G : E → E := fun x => WithLp.toLp 2 (fun i => g i x)
  have hG : Continuous G := by
    apply continuousOn_univ.mp
    have hG₀ : ContDiffOn ℝ 0 G (Set.univ : Set E) := by
      apply (contDiffOn_piLp 2).mpr
      intro i
      exact contDiffOn_zero.mpr (hg i).continuousOn
    exact contDiffOn_zero.mp hG₀
  have hcoord : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 2,
      g i x = w.weakGrad x i :=
    ae_all_iff.mpr hg_ae
  have hGΩ : G =ᵐ[volume.restrict Ω] w.weakGrad := by
    filter_upwards [hcoord] with x hx
    apply PiLp.ext
    intro i
    exact hx i
  let wΩ : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) u Ω :=
    DeGiorgi.MemW1pWitness.restrict hopen inter_subset_right wp
  have hweak : ∀ i : Fin 2,
      DeGiorgi.HasWeakPartialDeriv i (fun x => G x i) v Ω := by
    intro i
    have hi : DeGiorgi.HasWeakPartialDeriv i
        (fun x => w.weakGrad x i) u Ω := wΩ.isWeakGrad i
    exact weakPartial_congr_ae hi hvΩ.symm
      (hGΩ.symm.mono fun x hx => congrArg (fun z : E => z i) hx)
  have hvC1 := contDiffOn_one_closure_of_continuous_weak_partials
    hopen hconv hv hG hweak
  have hvDeriv := hasFDerivWithinAt_closure_of_continuous_weak_partials
    hopen hconv hv hG hweak
  rw [hclosure] at hvC1 hvDeriv
  exact ⟨v, G, hv, hG, hvΩ, hGΩ, hvC1, fun x _ => hvDeriv x⟩

end RadialPower.ProjectedLinear
