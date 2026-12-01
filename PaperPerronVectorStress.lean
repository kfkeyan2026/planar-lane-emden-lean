import PaperPerronPoleExpansion
import ReducedFixedPoleStress

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric PlanarPDE
open PlanarPDE.NormalizedBoundary
open RadialPower.ReducedEquations
open scoped Topology ContDiff
namespace PlanarArxiv.Perron
local notation "E" => PlanarPDE.Plane
variable {ι : Type*} [DecidableEq ι]

theorem poleRegular_gradient_at_pole_robin (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, a i ≠ a j) :
    DeGiorgi.smoothGradField (poleRegular D hg F a c i) (a i) =
      (-(c i/2)) • DeGiorgi.smoothGradField (robinValue D hg) (a i)+
      ∑ j ∈ F.erase i, c j • DeGiorgi.smoothGradField (fun x => green D hg x (a j)) (a i) := by
  ext k
  have he := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
    (poleRegular_fderiv_at_pole_robin D hg F a c hi hFD hsep)
  simpa only [DeGiorgi.smoothGradField,PiLp.toLp_apply,PiLp.smul_apply,
    PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,smul_apply,smul_eq_mul,
    add_apply,sum_apply] using he

theorem finite_green_eq_logPolePotential (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F) :
    (fun x => ∑ j ∈ F, c j*green D hg x (a j)) =
      logPolePotential (a i) (c i) (poleRegular D hg F a c i) := by
  funext x
  exact finite_green_pole_decomposition D hg F a c hi x

/-- Signed finite Green coefficients give an exact, radius-independent
translation stress on every sufficiently small genuine circle. -/
theorem finite_green_pair_local_circle_stress (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c d : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, a i ≠ a j) :
    ∃ R > 0, closedBall (a i) R ⊆ D.region ∧
      (∀ j ∈ F.erase i, a j ∉ closedBall (a i) R) ∧
      ∀ r, 0 < r → r < R →
        circleStressFlux (a i) r
          (DeGiorgi.smoothGradField (fun x => ∑ j ∈ F, c j*green D hg x (a j)))
          (DeGiorgi.smoothGradField (fun x => ∑ j ∈ F, d j*green D hg x (a j))) =
          (c i*d i) • DeGiorgi.smoothGradField (robinValue D hg) (a i)-
            ∑ j ∈ F.erase i, (c i*d j+d i*c j) •
              DeGiorgi.smoothGradField (fun x => green D hg x (a j)) (a i) := by
  obtain ⟨R,hR,hball,hother,hc,hΔc,_⟩ :=
    finite_green_local_pole_expansion D hg F a c hi hFD hsep
  have hdfield (x : E) (hx : x ∈ closedBall (a i) R) :=
    poleRegular_harmonic_field D hg F a d hi hFD (hball hx)
      (fun j hj he => hother j hj (he ▸ hx))
  refine ⟨R,hR,hball,hother,?_⟩
  intro r hr hrR
  rw [finite_green_eq_logPolePotential D hg F a c hi,
    finite_green_eq_logPolePotential D hg F a d hi,
    actual_log_pole_stress_fixed_radius hr hrR (hc.mono ball_subset_closedBall)
      (fun x hx => (hdfield x (ball_subset_closedBall hx)).1.contDiffWithinAt)
      (fun x hx => hΔc x (ball_subset_closedBall hx))
      (fun x hx => (hdfield x (ball_subset_closedBall hx)).2),
    poleRegular_gradient_at_pole_robin D hg F a d hi hFD hsep,
    poleRegular_gradient_at_pole_robin D hg F a c hi hFD hsep]
  let Rg := DeGiorgi.smoothGradField (robinValue D hg) (a i)
  let Gg := fun j => DeGiorgi.smoothGradField (fun x => green D hg x (a j)) (a i)
  change (-c i) • (-(d i/2) • Rg+∑ j ∈ F.erase i,d j • Gg j)+
    (-d i) • (-(c i/2) • Rg+∑ j ∈ F.erase i,c j • Gg j) =
    (c i*d i) • Rg-∑ j ∈ F.erase i,(c i*d j+d i*c j) • Gg j
  simp only [smul_add,smul_smul,Finset.smul_sum]
  have he : (∑ j ∈ F.erase i,(-c i*d j) • Gg j)+
      (∑ j ∈ F.erase i,(-d i*c j) • Gg j) =
      -(∑ j ∈ F.erase i,(c i*d j+d i*c j) • Gg j) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←add_smul,←neg_smul]
    congr 1
    ring
  calc
    _ = ((-c i)*(-(d i/2))+(-d i)*(-(c i/2))) • Rg+
        ((∑ j ∈ F.erase i,(-c i*d j) • Gg j)+
          (∑ j ∈ F.erase i,(-d i*c j) • Gg j)) := by module
    _ = _ := by
      rw [he,sub_eq_add_neg]
      congr 2
      ring

end PlanarArxiv.Perron
