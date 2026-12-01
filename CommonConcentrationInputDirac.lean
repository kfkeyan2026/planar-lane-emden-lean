import CommonConcentrationActualLocalization
import CommonConcentrationLocalNormIdentity
import CommonConcentrationDomainCover
import CommonConcentrationFixedRadiusNearEquality
import CommonConcentrationNormGap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology BigOperators
namespace PlanarPDE.CommonConcentration
open GreenQuotient EnergyGrowth LeastEnergy.Actual NormalizedBoundary
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Every weak limit of the actual input energy probabilities is a Dirac.
The finite-cover mass gap is contradicted by the sharp actual PDE Young
near equality; no local potential or concentration bound is assumed. -/
theorem actual_input_weak_limit_is_dirac (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)))
    (μ : ProbabilityMeasure (closure D.region))
    (hweak : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ)) :
    ∃ a : closure D.region, μ = diracProba a := by
  classical
  by_contra hn
  have hnd : ∀ a : closure D.region, μ ≠ diracProba a := by
    simpa only [not_exists] using hn
  obtain ⟨F,hF,ρ,hρ,hcover,α,hα,hα1,hmass⟩ :=
    normalized_power_nondirac_physical_cover D (fun n => (Z n).v)
      (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
      (fun n => p n+1) (fun n => by linarith [hp n]) hweak hnd
  obtain ⟨R,hR,_hdiam,hlocal⟩ := actual_normalized_local_estimates D hg
  let E := fun n => solutionEnergy (Z n)
  let r := fun n => (p n+1)/p n
  let s := fun n => q n+1
  let σ := fun n => 1/(p n+1)+1/(q n+1)
  let C := fun n => lpNorm (logKernel R) (ENNReal.ofReal (1/σ n)) volume
  let A := fun n => (E n)^(-(1-σ n))
  let c := fun n => (E n)^(p n/(p n+1))
  let f := fun n => D.region.indicator (fun x => ((Z n).v x)^(p n)/c n)
  let U := fun n x => (Z n).u x/c n
  let I := {a // a ∈ F}
  let B := ∑ a : I, localizationRemainder D.region R (ρ a.val)
  have hE (n : ℕ) : 0 < E n :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hA (n : ℕ) : 0 < A n := Real.rpow_pos_of_pos (hE n) _
  have hdom (n : ℕ) : A n ≤ C n := (hlocal (hp n) (hq n) (Z n)).1
  have hC (n : ℕ) : 0 < C n := (hA n).trans_le (hdom n)
  obtain ⟨hAC,hCt,_⟩ := energy_kernel_near_equality_of_norm_domination
    hR hp hq hpt hqt hE hEt hdom
  have hr : Tendsto r atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp hpt)
    simp only [add_zero] at ht
    convert! ht using 1
    ext n
    dsimp only [r,Function.comp_def]
    have hp0 : p n ≠ 0 := by linarith [hp n]
    field_simp
  have hs : Tendsto s atTop atTop := tendsto_atTop_add_const_right atTop 1 hqt
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => localizationRemainder_nonneg _ _ _
  have hBi (a : I) : localizationRemainder D.region R (ρ a.val) ≤ B := by
    dsimp only [B]
    exact Finset.single_le_sum (fun b _ => localizationRemainder_nonneg D.region R (ρ b.val))
      (Finset.mem_univ a)
  have hI : Nonempty I := by
    obtain ⟨a,ha⟩ := hF
    exact ⟨⟨a,ha⟩⟩
  have hJ : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hI
  apply no_fixed_mass_gap hJ hα hα1 hr hs hCt hAC
  filter_upwards [hmass] with n hn
  have hr0 : 0 < r n := div_pos (by linarith [hp n]) (by linarith [hp n])
  have hs0 : 0 < s n := by dsimp only [s]; linarith [hq n]
  obtain ⟨_,_,_,_,_,_,hUL,hUnorm,_⟩ :=
    actual_normalized_energy_source D hg (hp n) (hq n) (Z n)
  have hbudget : 0 ≤ C n*α^(1/r n)+B := add_nonneg
    (mul_nonneg (hC n).le (Real.rpow_nonneg hα.le _)) hB
  have hall (a : I) : lpNorm (U n) (ENNReal.ofReal (s n))
      (volume.restrict (D.region ∩ ball (a.val : Plane) (ρ a.val))) ≤
      C n*α^(1/r n)+B := by
    have hN := (actual_normalized_energy_local_norms D hg (hp n) (hq n) (Z n)
      (A := D.region ∩ ball (a.val : Plane) (2*ρ a.val))
      (D.isOpen.measurableSet.inter measurableSet_ball) inter_subset_left).1
    change lpNorm (f n) (ENNReal.ofReal (r n))
      (volume.restrict (D.region ∩ ball (a.val : Plane) (2*ρ a.val))) =
      ((∫x in D.region ∩ ball (a.val : Plane) (2*ρ a.val),((Z n).v x)^(p n+1))/E n)^(1/r n) at hN
    obtain ⟨_,_,_,hEV,_⟩ := classical_solution_energy_identity D hg
      (by linarith [hp n] : 1 < p n) (by linarith [hq n] : 1 < q n) (Z n)
    change E n = ∫x in D.region,((Z n).v x)^(p n+1) at hEV
    have hmn : (∫x in D.region ∩ ball (a.val : Plane) (2*ρ a.val),
        ((Z n).v x)^(p n+1))/E n ≤ α := by
      rw [hEV]
      exact hn a.val a.property
    have hm0 : 0 ≤ (∫x in D.region ∩ ball (a.val : Plane) (2*ρ a.val),
        ((Z n).v x)^(p n+1))/E n := by
      apply div_nonneg _ (hE n).le
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (D.isOpen.measurableSet.inter measurableSet_ball)] with x hx
      exact Real.rpow_nonneg ((Z n).positive_v x hx.1).le _
    have hnear : lpNorm (f n) (ENNReal.ofReal (r n))
        (volume.restrict (D.region ∩ ball (a.val : Plane) (2*ρ a.val))) ≤ α^(1/r n) := by
      rw [hN]
      exact Real.rpow_le_rpow hm0 hmn (one_div_nonneg.mpr hr0.le)
    have hl := (hlocal (hp n) (hq n) (Z n)).2
      (ball (a.val : Plane) (2*ρ a.val)) (D.region ∩ ball (a.val : Plane) (ρ a.val))
      measurableSet_ball (D.isOpen.measurableSet.inter measurableSet_ball) inter_subset_left
      (ρ a.val) (hρ a.val) (by
        intro x hx y hy
        have hxR : dist x (a.val : Plane) < ρ a.val := hx.2
        have hyR : 2*ρ a.val ≤ dist y (a.val : Plane) := le_of_not_gt hy.2
        have hd := dist_triangle y x (a.val : Plane)
        rw [dist_comm y x] at hd
        rw [←dist_eq_norm]
        linarith)
    change lpNorm (U n) (ENNReal.ofReal (s n)) _ ≤
      C n*lpNorm (f n) (ENNReal.ofReal (r n)) _ + _ at hl
    exact hl.trans (add_le_add (mul_le_mul_of_nonneg_left hnear (hC n).le) (hBi a))
  have hcoverI : ∀ x ∈ D.region, ∃ a : I, x ∈ ball (a.val : Plane) (ρ a.val) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := hcover x (subset_closure hx)
    exact ⟨⟨a,ha⟩,hxa⟩
  have hf := normalized_finite_cover_estimate D.isOpen.measurableSet
    (fun a : I => (a.val : Plane)) (fun a : I => ρ a.val) hcoverI hs0 hbudget hUL hall
  rw [hUnorm] at hf
  exact hf

end PlanarPDE.CommonConcentration
