import PaperGreenRates
import CommonConcentrationOriginalStatement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.CommonConcentration
open scoped Topology
namespace PlanarArxiv.Concentration
variable (D : Domain) (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)

include hg in
/-- Every prescribed subsequence admits a single further subsequence for the two
probability laws and the scaled energy. No assumption is made on the exponent ratio
or on the finite prefix of either exponent sequence. -/
theorem common_weak_subsequence (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop)
    (hqt : Tendsto q atTop atTop) (Z : ∀n,Solution D (p n) (q n))
    (hB : ∃ B : ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B)
    (j : ℕ→ℕ) (hj : StrictMono j) :
    ∃ k : ℕ→ℕ, StrictMono k ∧ ∃ L : ℝ, atomMass ≤ L ∧
      Tendsto (fun n=>P (p (j (k n))) (q (j (k n)))*solutionEnergy (Z (j (k n)))) atTop (𝓝 L) ∧
      ∃ hp : ∀ n,2≤p (j (k n)), ∃ hq : ∀ n,2≤q (j (k n)),
      ∃ νv νu : ProbabilityMeasure (closure D.region),
        Tendsto (fun n=>domainPowerClosureProbability D (Z (j (k n))).v
          (Z (j (k n))).continuous_v (Z (j (k n))).positive_v (p (j (k n))+1)
          (by linarith [hp n])) atTop (𝓝 νv) ∧
        Tendsto (fun n=>domainPowerClosureProbability D (Z (j (k n))).u
          (Z (j (k n))).continuous_u (Z (j (k n))).positive_u (q (j (k n))+1)
          (by linarith [hq n])) atTop (𝓝 νu) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  obtain ⟨B,hB⟩ := hB
  obtain ⟨N,hN⟩ := eventual_exponents_above_two (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
  let i := fun n : ℕ=>n+N
  have hi : StrictMono i := fun _ _ h=>Nat.add_lt_add_right h N
  let J := j ∘ i
  have hJ := hj.comp hi
  have hp (n : ℕ) : 2≤p (J n) := (hN _ (Nat.le_add_left N n)).1
  have hq (n : ℕ) : 2≤q (J n) := (hN _ (Nat.le_add_left N n)).2
  let E := fun n=>P (p (J n)) (q (J n))*solutionEnergy (Z (J n))
  have hmem (n : ℕ) : E n∈Icc 0 B :=
    ⟨mul_nonneg (harmonic_exponent_normalization (hp n) (hq n)).1.le
      (GreenOperator.positive_solution_quotient D hg (hp n) (hq n) (Z (J n))).1.le,hB _⟩
  obtain ⟨L,_,a,ha,hL⟩ := isCompact_Icc.tendsto_subseq hmem
  have hmin : atomMass ≤ L := by
    obtain ⟨C,hC,hbudget⟩ := GreenOperator.actual_quotient_energy_value_budget D hg
    have hr := minimum_log_rate_tendsto_zero (p:=fun n=>p (J (a n))) (q:=fun n=>q (J (a n)))
      ((hpt.comp hJ.tendsto_atTop).comp ha.tendsto_atTop)
      ((hqt.comp hJ.tendsto_atTop).comp ha.tendsto_atTop)
    have hsmall : Tendsto (fun n=>C*(Real.log (min (p (J (a n))) (q (J (a n))))/
        min (p (J (a n))) (q (J (a n))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul hr
    have hlo : ∀ n, atomMass-C*(Real.log (min (p (J (a n))) (q (J (a n))))/
        min (p (J (a n))) (q (J (a n)))) ≤ E (a n) := by
      intro n
      let m := a n
      have hd := (abs_le.mp (hbudget _ _ (hp m) (hq m))).1
      have hP := (harmonic_exponent_normalization (hp m) (hq m)).1
      have hm := mul_le_mul_of_nonneg_left
        (GreenOperator.positive_solution_energy_lower D hg (hp m) (hq m) (Z (J m))) hP.le
      change P (p (J m)) (q (J m))*GreenOperator.energyValue D hg _ _ (hp m) (hq m)
          ≤ E (a n) at hm
      change -(C*Real.log (min (p (J m)) (q (J m)))/min (p (J m)) (q (J m))) ≤
        P (p (J m)) (q (J m))*GreenOperator.energyValue D hg _ _ (hp m) (hq m)-atomMass at hd
      rw [mul_div_assoc] at hd
      linarith only [hd,hm]
    have ht := (tendsto_const_nhds (x:=atomMass)).sub hsmall
    simpa only [sub_zero] using le_of_tendsto_of_tendsto' ht hL hlo
  let νv := fun n=>domainPowerClosureProbability D (Z (J (a n))).v (Z (J (a n))).continuous_v
    (Z (J (a n))).positive_v _ (show 0<p (J (a n))+1 by linarith [hp (a n)])
  let νu := fun n=>domainPowerClosureProbability D (Z (J (a n))).u (Z (J (a n))).continuous_u
    (Z (J (a n))).positive_u _ (show 0<q (J (a n))+1 by linarith [hq (a n)])
  obtain ⟨v,b,hb,hv⟩ := compact_probability_subsequence νv
  obtain ⟨u,c,hc,hu⟩ := compact_probability_subsequence (νu ∘ b)
  refine ⟨i ∘ a ∘ b ∘ c,hi.comp (ha.comp (hb.comp hc)),L,hmin,
    (hL.comp hb.tendsto_atTop).comp hc.tendsto_atTop,
    fun n=>hp (a (b (c n))),fun n=>hq (a (b (c n))),v,u,hv.comp hc.tendsto_atTop,hu⟩

end PlanarArxiv.Concentration
