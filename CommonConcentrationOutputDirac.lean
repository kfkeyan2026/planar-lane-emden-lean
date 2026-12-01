import CommonConcentrationActualLocalization
import CommonConcentrationLocalNormIdentity
import CommonConcentrationFixedRadiusNearEquality
import CommonConcentrationNormGap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient EnergyGrowth LeastEnergy.Actual NormalizedBoundary
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Vanishing local source mass gives a vanishing normalized output norm.
The sharp kernel diverges, so the actual fixed far-field error disappears. -/
theorem local_norm_ratio_tendsto_zero
    {L A C m r : ℕ → ℝ} {B : ℝ}
    (hL : ∀ n, 0 ≤ L n) (hA : ∀ n, 0 < A n) (hC : ∀ n, 0 < C n)
    (hr : Tendsto r atTop (𝓝 1)) (hm : Tendsto m atTop (𝓝 0))
    (hCt : Tendsto C atTop atTop)
    (hAC : Tendsto (fun n => A n/C n) atTop (𝓝 1))
    (hbound : ∀ n, L n ≤ C n*(m n)^(1/r n)+B) :
    Tendsto (fun n => L n/A n) atTop (𝓝 0) := by
  have hrinv : Tendsto (fun n => 1/r n) atTop (𝓝 1) := by
    simpa only [one_div,inv_one] using hr.inv₀ one_ne_zero
  have hmroot : Tendsto (fun n => (m n)^(1/r n)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow one_ne_zero] using hm.rpow hrinv (Or.inr zero_lt_one)
  have hright : Tendsto (fun n => (C n*(m n)^(1/r n)+B)/A n) atTop (𝓝 0) := by
    have ht := (hmroot.add (hCt.const_div_atTop B)).div hAC one_ne_zero
    simp only [zero_add,zero_div] at ht
    convert! ht using 1
    ext n
    simp only [Pi.div_apply]
    field_simp [(hA n).ne',(hC n).ne']
  apply squeeze_zero (fun n => div_nonneg (hL n) (hA n).le) _ hright
  intro n
  exact div_le_div_of_nonneg_right (hbound n) (hA n).le

/-- For the original positive PDE solutions, convergence of the normalized
input powers to a Dirac forces the normalized output powers to the same
Dirac. No second concentration point or output-tail hypothesis is used. -/
theorem actual_output_concentrates_at_input_dirac (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)))
    (a : closure D.region)
    (hinput : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a))) :
    Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)) := by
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
  let μV := fun n => domainPowerClosureProbability D (Z n).v
    (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])
  let μU := fun n => domainPowerClosureProbability D (Z n).u
    (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n])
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
  have hUnorm (n : ℕ) : lpNorm (U n) (ENNReal.ofReal (s n))
      (volume.restrict D.region) = A n := by
    exact (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).2.2.2.2.2.2.2.1
  apply probability_tendsto_dirac_of_real_compl_ball μU a
  intro ρ hρ
  let m := fun n => (μV n : Measure (closure D.region)).real (ball a (ρ/2))ᶜ
  let T := D.region ∩ (ball (a : Plane) ρ)ᶜ
  let L := fun n => lpNorm (U n) (ENNReal.ofReal (s n)) (volume.restrict T)
  have hm : Tendsto m atTop (𝓝 0) :=
    probability_real_compl_ball_tendsto_zero hinput (half_pos hρ)
  have hL0 (n : ℕ) : 0 ≤ L n := lpNorm_nonneg
  have hbound (n : ℕ) : L n ≤ C n*(m n)^(1/r n)+localizationRemainder D.region R (ρ/2) := by
    have hn := actual_normalized_energy_local_probability_norms D hg (hp n) (hq n) (Z n)
      (show MeasurableSet (ball (a : Plane) (ρ/2))ᶜ from measurableSet_ball.compl)
    have hpre : (Subtype.val ⁻¹' (ball (a : Plane) (ρ/2))ᶜ : Set (closure D.region)) =
        (ball a (ρ/2))ᶜ := rfl
    have hnear : lpNorm (f n) (ENNReal.ofReal (r n))
        (volume.restrict (D.region ∩ (ball (a : Plane) (ρ/2))ᶜ)) = (m n)^(1/r n) := by
      simpa only [hpre] using hn.1
    have hl := (hlocal (hp n) (hq n) (Z n)).2
      (ball (a : Plane) (ρ/2))ᶜ T measurableSet_ball.compl
      (D.isOpen.measurableSet.inter measurableSet_ball.compl) inter_subset_left
      (ρ/2) (half_pos hρ) (by
        intro x hx y hy
        have hxR : ρ ≤ dist x (a : Plane) := le_of_not_gt hx.2
        have hyR : dist y (a : Plane) < ρ/2 := by
          exact mem_ball.mp (not_not.mp hy.2)
        have hd := dist_triangle x y (a : Plane)
        rw [← dist_eq_norm]
        linarith)
    change L n ≤ C n*lpNorm (f n) (ENNReal.ofReal (r n))
      (volume.restrict (D.region ∩ (ball (a : Plane) (ρ/2))ᶜ)) + _ at hl
    rwa [hnear] at hl
  have hratio : Tendsto (fun n => L n/A n) atTop (𝓝 0) :=
    local_norm_ratio_tendsto_zero hL0 hA hC hr hm hCt hAC hbound
  have hpower : Tendsto (fun n => (L n/A n)^(s n)) atTop (𝓝 0) :=
    variable_power_tendsto_zero hratio
      (Eventually.of_forall fun n => div_nonneg (hL0 n) (hA n).le)
      (Eventually.of_forall fun n => by dsimp only [s]; linarith [hq n])
  apply hpower.congr'
  filter_upwards [] with n
  have hn := (actual_normalized_energy_local_probability_norms D hg (hp n) (hq n) (Z n)
    (show MeasurableSet (ball (a : Plane) ρ)ᶜ from measurableSet_ball.compl)).2.2
  have hpre : (Subtype.val ⁻¹' (ball (a : Plane) ρ)ᶜ : Set (closure D.region)) =
      (ball a ρ)ᶜ := rfl
  rw [hpre] at hn
  change (L n/lpNorm (U n) (ENNReal.ofReal (s n)) (volume.restrict D.region))^(s n) = _ at hn
  rw [hUnorm n] at hn
  exact hn

end PlanarPDE.CommonConcentration
