import AllPathSourceRobinStressAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin

/-- Uniform convergence of actual boundary covectors implies convergence
of the true graph-integral boundary stress functional, with any fixed
continuous vector direction. -/
theorem boundary_covector_stress_flux_tendsto (D : Domain) (Γ : BoundaryGaussFunctional D)
    (L M : ℕ → Plane → (Plane →L[ℝ] ℝ)) (N : Plane → (Plane →L[ℝ] ℝ))
    (v : Plane → Plane)
    (hL : ∀n,ContinuousOn (L n) (frontier D.region))
    (hM : ∀n,ContinuousOn (M n) (frontier D.region))
    (hN : ContinuousOn N (frontier D.region)) (hv : ContinuousOn v (frontier D.region))
    (ht : ∀ε>0,∀ᶠn in atTop,∀x∈frontier D.region,
      ‖L n x-N x‖<ε ∧ ‖M n x-N x‖<ε) :
    Tendsto (fun n=>Γ.flux (fun x=>covectorStress (L n x) (M n x) (v x))) atTop
      (𝓝 (Γ.flux (fun x=>covectorStress (N x) (N x) (v x)))) := by
  have hcompact := D.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨A₀,hA₀⟩ := hcompact.exists_bound_of_continuousOn hN
  obtain ⟨R₀,hR₀⟩ := hcompact.exists_bound_of_continuousOn hv
  let A := |A₀|+1
  let R := |R₀|+1
  have hA : 0<A := by dsimp [A]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hNA (x : Plane) (hx : x∈frontier D.region) : ‖N x‖≤A :=
    (hA₀ x hx).trans ((le_abs_self A₀).trans (by dsimp [A]; linarith))
  have hvR (x : Plane) (hx : x∈frontier D.region) : ‖v x‖≤R :=
    (hR₀ x hx).trans ((le_abs_self R₀).trans (by dsimp [R]; linarith))
  let K := Γ.constant*(3*(2*A+1)*R)
  have hK : 0<K := by dsimp [K]; have := Γ.positive; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min 1 (ε/(2*K))
  have hδ : 0<δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ1 : δ≤1 := min_le_left _ _
  have hδε : δ*K≤ε/2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/(2*K))) hK.le
    change δ*K≤_ at hh
    convert! hh using 1
    field_simp
  filter_upwards [ht δ hδ] with n hn
  have hdiff (x : Plane) (hx : x∈frontier D.region) :
      ‖covectorStress (L n x) (M n x) (v x)-covectorStress (N x) (N x) (v x)‖≤
        3*(δ*(A+1)+A*δ)*R := by
    have hMb : ‖M n x‖≤A+1 := by
      have hh := norm_add_le (M n x-N x) (N x)
      rw [sub_add_cancel] at hh
      linarith [(hn x hx).2,hNA x hx]
    apply (covectorStress_difference_norm_le _ _ _ _ _).trans
    gcongr
    · exact (hn x hx).1.le
    · exact hNA x hx
    · exact (hn x hx).2.le
    · exact hvR x hx
  have hb := Γ.bound (by positivity : 0≤3*(δ*(A+1)+A*δ)*R) hdiff
  rw [Γ.sub (covectorStress_continuousOn (hL n) (hM n) hv)
    (covectorStress_continuousOn hN hN hv)] at hb
  rw [Real.dist_eq]
  apply hb.trans_lt
  have he : Γ.constant*(3*(δ*(A+1)+A*δ)*R)=δ*K := by dsimp [K]; ring
  rw [he]
  linarith

end PlanarPDE.AllPathSourceRobin
