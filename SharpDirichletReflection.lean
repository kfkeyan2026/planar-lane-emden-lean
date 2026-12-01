import ProjectionRigidPoisson
import LinearDirichletData
import SignedGreenPoissonAddition
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.SharpSchauder

open Set
open ProjectionBoundaryGeometry ProjectionWeak SignedGreen ProjectedLinear

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem dirichlet_odd_of_reflection
    {Omega : Set E}
    (hOmega : IsOpen Omega)
    (hb : Bornology.IsBounded Omega)
    (e : E ≃ₗᵢ[ℝ] E)
    (hinv : ∀ x, e x ∈ Omega ↔ x ∈ Omega)
    {f P : E → ℝ}
    (hodd : ∀ x, f (e x) = -f x)
    (hP : IsH01Poisson Omega f P)
    (hPC : ContinuousOn P (closure Omega)) :
    ∀ x ∈ closure Omega, P (e x) = -P x := by
  have hchart :
      (fun x : E => Rigid.chart e (0 : E) x) =
        (fun x : E => e x) := by
    funext x
    simp [Rigid.chart]
  have hpre :
      (Rigid.chart e (0 : E)) ⁻¹' Omega = Omega := by
    ext x
    change Rigid.chart e (0 : E) x ∈ Omega ↔ x ∈ Omega
    rw [show Rigid.chart e (0 : E) x = e x from congrFun hchart x]
    exact hinv x
  have hsource :
      f ∘ Rigid.chart e (0 : E) = (fun x => -f x) := by
    funext x
    change f (Rigid.chart e (0 : E) x) = -f x
    rw [show Rigid.chart e (0 : E) x = e x from congrFun hchart x]
    exact hodd x
  have hsolution :
      P ∘ Rigid.chart e (0 : E) = (fun x => P (e x)) := by
    funext x
    change P (Rigid.chart e (0 : E) x) = P (e x)
    rw [show Rigid.chart e (0 : E) x = e x from congrFun hchart x]
  have hPe :
      IsH01Poisson Omega (fun x => -f x) (fun x => P (e x)) := by
    have ht := Rigid.isH01Poisson_comp_chart e (0 : E) hOmega hP
    rw [hpre, hsource, hsolution] at ht
    exact ht
  have hneg :
      IsH01Poisson Omega (fun x => -f x) (fun x => -P x) := by
    simpa only [neg_one_mul] using
      ProjectedLinear.isH01Poisson_smul hOmega hP (-1 : ℝ)
  have hclosure : MapsTo (fun x : E => e x) (closure Omega) (closure Omega) := by
    have hs : closure Omega ⊆ (fun x : E => e x) ⁻¹' closure Omega :=
      closure_minimal
        (fun x hx => subset_closure ((hinv x).2 hx))
        (isClosed_closure.preimage e.continuous)
    exact hs
  have hPeC : ContinuousOn (fun x => P (e x)) (closure Omega) :=
    hPC.comp e.continuous.continuousOn hclosure
  have heq :
      EqOn (fun x => P (e x)) (fun x => -P x) (closure Omega) :=
    continuous_dirichlet_representatives_unique
      hOmega hb hPe hneg hPeC hPC.neg
  intro x hx
  exact heq hx

theorem dirichlet_zero_of_reflection_fixed
    {Omega : Set E}
    (hOmega : IsOpen Omega)
    (hb : Bornology.IsBounded Omega)
    (e : E ≃ₗᵢ[ℝ] E)
    (hinv : ∀ x, e x ∈ Omega ↔ x ∈ Omega)
    {f P : E → ℝ}
    (hodd : ∀ x, f (e x) = -f x)
    (hP : IsH01Poisson Omega f P)
    (hPC : ContinuousOn P (closure Omega)) :
    ∀ x ∈ closure Omega, e x = x → P x = 0 := by
  intro x hx hfix
  have heq :=
    dirichlet_odd_of_reflection hOmega hb e hinv hodd hP hPC x hx
  rw [hfix] at heq
  linarith

end RadialPower.SharpSchauder
