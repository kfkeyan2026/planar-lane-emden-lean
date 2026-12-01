import PaperClosureGradientExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter
open scoped Topology

namespace PlanarArxiv.Concentration

local notation "E" => PlanarPDE.Plane

private theorem eventually_one_div_succ_lt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hlarge : 1 / ε < (n : ℝ) + 1 := by linarith
  apply (div_lt_iff₀ hden).2
  simpa only [mul_comm ε ((n : ℝ) + 1)] using
    (div_lt_iff₀ hε).1 hlarge

/-- A single constant controls the ambient derivative at every interior point
of an open set with compact closure and original C² boundary charts. The
constant is chosen before the function and its common bound. -/
theorem original_C2_uniform_interior_gradient_bound_of_isCompact_closure
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hg : ∀ a ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : E → ℝ) (M : ℝ), 0 ≤ M →
        ContinuousOn u (closure Ω) →
        (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ closure Ω, |u x| ≤ M) →
        (∀ x ∈ Ω, |Laplacian.laplacian u x| ≤ M) →
        ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ C * M := by
  classical
  by_contra h
  have hbad (n : ℕ) :
      ∃ (u : E → ℝ) (M : ℝ) (x : E),
        0 ≤ M ∧ ContinuousOn u (closure Ω) ∧
        (∀ y ∈ Ω, ContDiffAt ℝ 2 u y) ∧
        (∀ y ∈ frontier Ω, u y = 0) ∧
        (∀ y ∈ closure Ω, |u y| ≤ M) ∧
        (∀ y ∈ Ω, |Laplacian.laplacian u y| ≤ M) ∧
        x ∈ Ω ∧ ((n : ℝ) + 1) * M < ‖fderiv ℝ u x‖ := by
    by_contra hn
    apply h
    refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
    intro u M hM hu hu2 hz hv hΔ x hx
    exact le_of_not_gt fun hgt =>
      hn ⟨u, M, x, hM, hu, hu2, hz, hv, hΔ, hx, hgt⟩
  choose u M x hM hu hu2 hz hv hΔ hx hgt using hbad
  let d (n : ℕ) : ℝ := ‖fderiv ℝ (u n) (x n)‖
  have hd (n : ℕ) : 0 < d n :=
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (hM n)).trans_lt (hgt n)
  let c (n : ℕ) : ℝ := (d n)⁻¹
  have hcp (n : ℕ) : 0 < c n := inv_pos.mpr (hd n)
  let v (n : ℕ) : E → ℝ := c n • u n
  have hscaled (n : ℕ) (z : ℝ) (hzM : |z| ≤ M n) :
      |c n * z| < 1 / ((n : ℝ) + 1) := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hquot : M n / d n < 1 / ((n : ℝ) + 1) :=
      (div_lt_div_iff₀ (hd n) hden).2 (by
        simpa only [one_mul, mul_comm (M n)] using hgt n)
    rw [abs_mul, abs_of_pos (hcp n)]
    calc
      c n * |z| ≤ c n * M n :=
        mul_le_mul_of_nonneg_left hzM (hcp n).le
      _ = M n / d n := by simp only [c, div_eq_mul_inv, mul_comm]
      _ < 1 / ((n : ℝ) + 1) := hquot
  have hvcont (n : ℕ) : ContinuousOn (v n) (closure Ω) := by
    change ContinuousOn (fun y => c n * u n y) (closure Ω)
    exact continuousOn_const.mul (hu n)
  have hv2 (n : ℕ) (y : E) (hy : y ∈ Ω) : ContDiffAt ℝ 2 (v n) y := by
    change ContDiffAt ℝ 2 (fun z => c n * u n z) y
    exact contDiffAt_const.mul (hu2 n y hy)
  have hvzero (n : ℕ) (y : E) (hy : y ∈ frontier Ω) : v n y = 0 := by
    change c n * u n y = 0
    rw [hz n y hy, mul_zero]
  have hvsmall (n : ℕ) (y : E) (hy : y ∈ closure Ω) :
      |v n y| < 1 / ((n : ℝ) + 1) :=
    hscaled n (u n y) (hv n y hy)
  have hΔsmall (n : ℕ) (y : E) (hy : y ∈ Ω) :
      |Laplacian.laplacian (v n) y| < 1 / ((n : ℝ) + 1) := by
    change |Laplacian.laplacian (c n • u n) y| < _
    rw [InnerProductSpace.laplacian_smul (c n) (hu2 n y hy)]
    exact hscaled n (Laplacian.laplacian (u n) y) (hΔ n y hy)
  have hunit (n : ℕ) : ‖fderiv ℝ (v n) (x n)‖ = 1 := by
    have hdiff : DifferentiableAt ℝ (u n) (x n) :=
      (hu2 n (x n) (hx n)).differentiableAt (by norm_num)
    have hderiv : fderiv ℝ (v n) (x n) = c n • fderiv ℝ (u n) (x n) := by
      change fderiv ℝ (fun y => c n*u n y) (x n)=_
      exact fderiv_const_mul hdiff (c n)
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (hcp n)]
    change (d n)⁻¹ * d n = 1
    exact inv_mul_cancel₀ (hd n).ne'
  have hvalues : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ (univ : Set E) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ T, |v n y| < ε := by
    intro T _ hT ε hε
    filter_upwards [eventually_one_div_succ_lt ε hε] with n hn y hy
    exact (hvsmall n y (hT hy).1).trans hn
  have hlap : ∀ T : Set E, IsCompact T → T ⊆ closure Ω ∩ (univ : Set E) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Ω ∩ T,
        |Laplacian.laplacian (v n) y| < ε := by
    intro T _ _ ε hε
    filter_upwards [eventually_one_div_succ_lt ε hε] with n hn y hy
    exact (hΔsmall n y hy.1).trans hn
  have hdecay := compact_closure_gradient_decay
    (O := (univ : Set E)) hΩ isOpen_univ
    (fun a ha => hg a ha.1) v
    (fun n => (hvcont n).mono inter_subset_left)
    (fun n y hy => hv2 n y hy.1)
    (fun n y hy => hvzero n y hy.1)
    hvalues hlap hc
    (fun y hy => ⟨hy, mem_univ y⟩)
  obtain ⟨n, hn⟩ := (hdecay 1 zero_lt_one).exists
  have hlt := hn (x n) ⟨hx n, subset_closure (hx n)⟩
  exact (lt_irrefl (1 : ℝ)) (hunit n ▸ hlt)

private theorem domain_region_open (D : PlanarPDE.Domain) : IsOpen D.region := D.isOpen

private theorem domain_closure_compact (D : PlanarPDE.Domain) :
    IsCompact (closure D.region) := D.compact

/-- Uniform interior gradient estimate up to the boundary of an original C²
domain. The estimate uses the ambient derivative at points of `D.region`. -/
theorem original_C2_uniform_interior_gradient_bound (D : PlanarPDE.Domain)
    (hg : ∀ a ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : E → ℝ) (M : ℝ), 0 ≤ M →
        ContinuousOn u (closure D.region) →
        (∀ x ∈ D.region, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ frontier D.region, u x = 0) →
        (∀ x ∈ closure D.region, |u x| ≤ M) →
        (∀ x ∈ D.region, |Laplacian.laplacian u x| ≤ M) →
        ∀ x ∈ D.region, ‖fderiv ℝ u x‖ ≤ C * M :=
  original_C2_uniform_interior_gradient_bound_of_isCompact_closure
    (domain_region_open D) (domain_closure_compact D) hg

/-- For a genuinely C¹ function on the closed domain, the same interior
estimate extends to the within derivative at every point of the closure. -/
theorem original_C2_uniform_within_gradient_bound (D : PlanarPDE.Domain)
    (hg : ∀ a ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : E → ℝ) (M : ℝ), 0 ≤ M →
        ContDiffOn ℝ 1 u (closure D.region) →
        (∀ x ∈ D.region, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ frontier D.region, u x = 0) →
        (∀ x ∈ closure D.region, |u x| ≤ M) →
        (∀ x ∈ D.region, |Laplacian.laplacian u x| ≤ M) →
        ∀ x ∈ closure D.region,
          ‖fderivWithin ℝ u (closure D.region) x‖ ≤ C * M := by
  have hΩ := domain_region_open D
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg
  obtain ⟨C, hC, hbound⟩ := original_C2_uniform_interior_gradient_bound D hg
  refine ⟨C, hC, ?_⟩
  intro u M hM hu hu2 hz hv hΔ x hx
  have hi := hbound u M hM hu.continuousOn hu2 hz hv hΔ
  have hG := hu.continuousOn_fderivWithin hUD (by norm_num)
  have : NeBot (𝓝[D.region] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : Tendsto (fun y => ‖fderivWithin ℝ u (closure D.region) y‖)
      (𝓝[D.region] x) (𝓝 ‖fderivWithin ℝ u (closure D.region) x‖) :=
    ((hG x hx).mono subset_closure).norm
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hy) subset_closure)]
  exact hi y hy

end PlanarArxiv.Concentration
