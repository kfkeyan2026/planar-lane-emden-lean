import PaperLocalEnergyFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open RadialPower.ReducedEquations RadialPower.ProjectedLinear
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem scaled_energy_flux_bound {s M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    {u v : E → ℝ} (a : E)
    (hb : ∀ θ, |s*u (physicalCircle a r θ)| ≤ M ∧
      |s*v (physicalCircle a r θ)| ≤ M ∧ ∀ j : Fin 2,
        |s*coordinatePartial u j (physicalCircle a r θ)| ≤ M ∧
        |s*coordinatePartial v j (physicalCircle a r θ)| ≤ M) :
    |s^2*(∫ θ in -Real.pi..Real.pi, r*
      (energyDifferenceFlux u v 0 (physicalCircle a r θ)*Real.cos θ+
       energyDifferenceFlux u v 1 (physicalCircle a r θ)*Real.sin θ))| ≤
        8*Real.pi*r*M^2 := by
  rw [←intervalIntegral.integral_const_mul]
  have hpoint (θ : ℝ) : |s^2*(r*
      (energyDifferenceFlux u v 0 (physicalCircle a r θ)*Real.cos θ+
       energyDifferenceFlux u v 1 (physicalCircle a r θ)*Real.sin θ))| ≤ 4*r*M^2 := by
    let x := physicalCircle a r θ
    have hj (j : Fin 2) : |s^2*energyDifferenceFlux u v j x| ≤ 2*M^2 := by
      have he : s^2*energyDifferenceFlux u v j x =
          (s*v x)*(s*coordinatePartial u j x)-(s*u x)*(s*coordinatePartial v j x) := by
        unfold energyDifferenceFlux
        ring
      rw [he]
      apply (abs_sub _ _).trans
      have h1 := mul_le_mul (hb θ).2.1 ((hb θ).2.2 j).1 (abs_nonneg _) hM
      have h2 := mul_le_mul (hb θ).1 ((hb θ).2.2 j).2 (abs_nonneg _) hM
      simp only [abs_mul] at h1 h2 ⊢
      dsimp only [x]
      nlinarith
    have he : s^2*(r*(energyDifferenceFlux u v 0 x*Real.cos θ+
        energyDifferenceFlux u v 1 x*Real.sin θ)) =
        r*((s^2*energyDifferenceFlux u v 0 x)*Real.cos θ+
          (s^2*energyDifferenceFlux u v 1 x)*Real.sin θ) := by ring
    rw [he,abs_mul,abs_of_nonneg hr]
    have h0 := mul_le_mul (hj 0) (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity : 0 ≤ 2*M^2)
    have h1 := mul_le_mul (hj 1) (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity : 0 ≤ 2*M^2)
    have ht := abs_add_le ((s^2*energyDifferenceFlux u v 0 x)*Real.cos θ)
      ((s^2*energyDifferenceFlux u v 1 x)*Real.sin θ)
    simp only [abs_mul,mul_one] at h0 h1 ht
    have hsum : |(s^2*energyDifferenceFlux u v 0 x)*Real.cos θ+
        (s^2*energyDifferenceFlux u v 1 x)*Real.sin θ| ≤ 4*M^2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsum hr).trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => s^2*(r*
      (energyDifferenceFlux u v 0 (physicalCircle a r θ)*Real.cos θ+
       energyDifferenceFlux u v 1 (physicalCircle a r θ)*Real.sin θ)))
    (C := 4*r*M^2)
    (a:= -Real.pi) (b:=Real.pi) (fun θ _ => by simpa only [Real.norm_eq_abs] using hpoint θ)
  rw [Real.norm_eq_abs,abs_of_pos (by linarith [Real.pi_pos] : 0<Real.pi- -Real.pi)] at hi
  exact hi.trans_eq (by ring)

/-- On a fixed interior disk the genuine scaled energy difference vanishes
as soon as the actual scaled values and coordinate derivatives are bounded
on its circle. No assumption about the ratio of the exponents is used. -/
theorem solution_scaled_energy_difference_tendsto_zero (D : Domain)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (Z : ∀ n, Solution D (p n) (q n)) (s : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hst : Tendsto s atTop atTop)
    {a : E} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region)
    (hbounded : ∃ M > 0, ∀ᶠ n in atTop, ∀ θ,
      |s n*(Z n).u (physicalCircle a r θ)| ≤ M ∧
      |s n*(Z n).v (physicalCircle a r θ)| ≤ M ∧ ∀ j : Fin 2,
        |s n*coordinatePartial (Z n).u j (physicalCircle a r θ)| ≤ M ∧
        |s n*coordinatePartial (Z n).v j (physicalCircle a r θ)| ≤ M) :
    Tendsto (fun n => s n*((∫ x in closedBall a r, (Z n).u x^(q n+1))-
      (∫ x in closedBall a r, (Z n).v x^(p n+1)))) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := hbounded
  let e (n : ℕ) := (∫ x in closedBall a r, (Z n).u x^(q n+1))-
      (∫ x in closedBall a r, (Z n).v x^(p n+1))
  have hflux (n : ℕ) : e n = ∫ θ in -Real.pi..Real.pi, r*
      (energyDifferenceFlux (Z n).u (Z n).v 0 (physicalCircle a r θ)*Real.cos θ+
       energyDifferenceFlux (Z n).u (Z n).v 1 (physicalCircle a r θ)*Real.sin θ) := by
    have hu := ((Z n).continuous_u.rpow_const (fun _ _ => Or.inr (by linarith [hq n] : 0 ≤ q n+1))).mono
      (hball.trans subset_closure)
    have hv := ((Z n).continuous_v.rpow_const (fun _ _ => Or.inr (by linarith [hp n] : 0 ≤ p n+1))).mono
      (hball.trans subset_closure)
    dsimp only [e]
    rw [←integral_sub (hu.integrableOn_compact (isCompact_closedBall a r))
      (hv.integrableOn_compact (isCompact_closedBall a r))]
    exact solution_local_energy_flux D (Z n) hr hball
  have hb : ∀ᶠ n in atTop, |s n*e n| ≤ (8*Real.pi*r*M^2)/(s n) := by
    filter_upwards [hbound] with n hn
    have h := scaled_energy_flux_bound hM.le hr.le a hn
    rw [←hflux n] at h
    apply (le_div_iff₀ (hs n)).mpr
    have he : |s n*e n| * s n = |s n^2*e n| := by
      rw [abs_mul,abs_mul,abs_of_pos (hs n),abs_of_nonneg (sq_nonneg (s n))]
      ring
    rwa [he]
  have ht : Tendsto (fun n => (8*Real.pi*r*M^2)/(s n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hst) :
        Tendsto (fun n => (8*Real.pi*r*M^2)*(s n)⁻¹) atTop (𝓝 ((8*Real.pi*r*M^2)*0)))
  have habs := squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg (s n*e n))) hb ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

end PlanarArxiv.Concentration
