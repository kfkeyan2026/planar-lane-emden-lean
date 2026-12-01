import ReversePohozaevGradientFlux
import ReversePohozaevSourceUpper
import ReversePohozaevSingularFlux
import ReversePohozaevLimitAlgebra
import PlaneLogBarrier

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_outer_pohozaev_mass_inequality
    {R a b : ℝ} (hR : 0 < R)
    (p q A B e : ℕ → ℝ) (u v : ℕ → Plane → ℝ) (ξ : ℕ → Plane)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hA : ∀ n, 0 < A n) (hB : ∀ n, 0 < B n)
    (he : ∀ n, 0 ≤ e n) (helim : Tendsto e atTop (𝓝 0))
    (hu : ∀ n, ∀ x ∈ closedBall (ξ n) R, ContDiffAt ℝ 2 (u n) x)
    (hv : ∀ n, ∀ x ∈ closedBall (ξ n) R, ContDiffAt ℝ 2 (v n) x)
    (hupos : ∀ n, ∀ x ∈ closedBall (ξ n) R, 0 < u n x)
    (hvpos : ∀ n, ∀ x ∈ closedBall (ξ n) R, 0 < v n x)
    (hpu : ∀ n, ∀ x ∈ closedBall (ξ n) R,
      -Laplacian.laplacian (u n) x = (v n x)^(p n))
    (hpv : ∀ n, ∀ x ∈ closedBall (ξ n) R,
      -Laplacian.laplacian (v n) x = (u n x)^(q n))
    (hupper : ∀ᶠ n in atTop, ∀ x ∈ closedBall (ξ n) R,
      u n x/A n ≤ 1+e n ∧ v n x/B n ≤ 1+e n)
    (hmu : ∀ r ∈ Ioc 0 R, Tendsto
      (fun n => (q n/A n)*(∫ x in closedBall (ξ n) r, (v n x)^(p n)))
      atTop (𝓝 (2*Real.pi*a)))
    (hnu : ∀ r ∈ Ioc 0 R, Tendsto
      (fun n => (p n/B n)*(∫ x in closedBall (ξ n) r, (u n x)^(q n)))
      atTop (𝓝 (2*Real.pi*b)))
    (H J : Plane → ℝ) (hH : ContDiffOn ℝ 1 H (ball 0 (2*R)))
    (hJ : ContDiffOn ℝ 1 J (ball 0 (2*R)))
    (hgU : ∀ r ∈ Ioc 0 R, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x : Plane, r/2 ≤ ‖x‖ → ‖x‖ ≤ r →
        ‖DeGiorgi.smoothGradField (fun y => q n/A n*u n y) (ξ n+x) -
          DeGiorgi.smoothGradField (logPolePotential 0 (2*Real.pi*a) H) x‖ < ε)
    (hgV : ∀ r ∈ Ioc 0 R, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x : Plane, r/2 ≤ ‖x‖ → ‖x‖ ≤ r →
        ‖DeGiorgi.smoothGradField (fun y => p n/B n*v n y) (ξ n+x) -
          DeGiorgi.smoothGradField (logPolePotential 0 (2*Real.pi*b) J) x‖ < ε) :
    a*b ≤ 2*(a+b) := by
  let W : ℕ → Plane → ℝ := fun n y => q n / A n * u n y
  let Z : ℕ → Plane → ℝ := fun n y => p n / B n * v n y
  let U : Plane → ℝ := logPolePotential 0 (2 * Real.pi * a) H
  let V : Plane → ℝ := logPolePotential 0 (2 * Real.pi * b) J
  let F : ℝ → ℝ := fun r => actualCrossFlux U V 0 r

  have hrestrict {r : ℝ} (hr : r ≤ R) (n : ℕ) :
      closedBall (ξ n) r ⊆ closedBall (ξ n) R := by
    intro x hx
    exact mem_closedBall.mpr ((mem_closedBall.mp hx).trans hr)

  have hcircle {r : ℝ} (hr : 0 < r) (c : Plane) (θ : ℝ) :
      physicalCircle c r θ ∈ closedBall c r := by
    rw [physicalCircle_eq_circle]
    apply circlePoint_mem_closedBall; positivity

  have hcircleDist {r : ℝ} (hr : 0 < r) (θ : ℝ) :
      dist (physicalCircle 0 r θ) 0 = r := by
    rw [physicalCircle_eq_circle]
    apply circlePoint_dist; positivity

  have hpoleCircle {r : ℝ} (hr : r ∈ Ioc 0 R)
      (G : Plane → ℝ) (hG : ContDiffOn ℝ 1 G (ball 0 (2 * R)))
      (c : ℝ) (θ : ℝ) :
      ContDiffAt ℝ 1 (logPolePotential 0 c G) (physicalCircle 0 r θ) := by
    have hd : dist (physicalCircle 0 r θ) 0 = r := hcircleDist hr.1 θ
    have hx : physicalCircle 0 r θ ≠ (0 : Plane) := by
      intro hx
      rw [hx, dist_self] at hd
      linarith [hr.1]
    have hmem : physicalCircle 0 r θ ∈ ball (0 : Plane) (2 * R) := by
      apply mem_ball.mpr
      rw [hd]
      linarith [hr.2]
    have hGreg : ContDiffAt ℝ 1 G (physicalCircle 0 r θ) :=
      hG.contDiffAt (isOpen_ball.mem_nhds hmem)
    have hlog : ContDiffAt ℝ 1
        (fun y : Plane => Real.log ‖y - 0‖) (physicalCircle 0 r θ) :=
      (PlaneLiouville.log_norm_C2 hx).of_le (by norm_num)
    change ContDiffAt ℝ 1
      (fun y : Plane => (-c / (2 * Real.pi)) * Real.log ‖y - 0‖ + G y)
      (physicalCircle 0 r θ)
    exact (contDiffAt_const.mul hlog).add hGreg

  have hFupper : ∀ r ∈ Ioc 0 R, F r ≤ 4 * Real.pi * (a + b) := by
    intro r hr
    have hW : ∀ n θ, ContDiffAt ℝ 1 (W n) (physicalCircle (ξ n) r θ) := by
      intro n θ
      have hx : physicalCircle (ξ n) r θ ∈ closedBall (ξ n) R :=
        hrestrict hr.2 n (hcircle hr.1 (ξ n) θ)
      exact (contDiffAt_const.mul (hu n _ hx)).of_le (by norm_num)
    have hZ : ∀ n θ, ContDiffAt ℝ 1 (Z n) (physicalCircle (ξ n) r θ) := by
      intro n θ
      have hx : physicalCircle (ξ n) r θ ∈ closedBall (ξ n) R :=
        hrestrict hr.2 n (hcircle hr.1 (ξ n) θ)
      exact (contDiffAt_const.mul (hv n _ hx)).of_le (by norm_num)
    have hU : ∀ θ, ContDiffAt ℝ 1 U (physicalCircle 0 r θ) := by
      intro θ
      exact hpoleCircle hr H hH (2 * Real.pi * a) θ
    have hV : ∀ θ, ContDiffAt ℝ 1 V (physicalCircle 0 r θ) := by
      intro θ
      exact hpoleCircle hr J hJ (2 * Real.pi * b) θ
    have hflux : Tendsto
        (fun n => actualCrossFlux (W n) (Z n) (ξ n) r)
        atTop (𝓝 (F r)) :=
      annular_gradients_flux_limit hr.1 W Z ξ U V
        hW hZ hU hV (hgU r hr) (hgV r hr)
    have hbound : ∀ᶠ n in atTop,
        actualCrossFlux (W n) (Z n) (ξ n) r ≤
          2 * (1 + e n) *
            ((q n / A n) * (∫ x in closedBall (ξ n) r, (v n x)^(p n)) +
              (p n / B n) * (∫ x in closedBall (ξ n) r, (u n x)^(q n))) := by
      filter_upwards [hupper] with n hn
      have hactual := normalized_boundary_flux_le_sources
        (hp n) (hq n) (hA n) (hB n) (he n) hr.1
        (fun x hx => hu n x (hrestrict hr.2 n hx))
        (fun x hx => hv n x (hrestrict hr.2 n hx))
        (fun x hx => hupos n x (hrestrict hr.2 n hx))
        (fun x hx => hvpos n x (hrestrict hr.2 n hx))
        (fun x hx => (hn x (hrestrict hr.2 n hx)).1)
        (fun x hx => (hn x (hrestrict hr.2 n hx)).2)
        (fun x hx => hpu n x (hrestrict hr.2 n hx))
        (fun x hx => hpv n x (hrestrict hr.2 n hx))
      simpa only [actualCrossFlux, W, Z] using hactual
    exact fixed_radius_flux_le helim (hmu r hr) (hnu r hr) hflux hbound

  obtain ⟨K, _hK, herror⟩ := actual_log_pole_flux_error
    (a := a) (b := b) hR hH hJ
  have hFerror : ∀ r ∈ Ioc 0 R,
      |F r - 2 * Real.pi * a * b| ≤
        2 * Real.pi * (r * (|a| + |b|) * K + 2 * r^2 * K^2) := by
    intro r hr
    simpa only [F, U, V, actualCrossFlux] using herror r hr.1 hr.2
  exact mass_product_le_of_small_radius_flux hR F hFupper hFerror

end RadialPower.ReversePohozaev
