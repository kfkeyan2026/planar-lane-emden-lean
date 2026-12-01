import RadialEntireUniformDecay
import RadialWeightedCompactLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

theorem finite_power_weighted_source_limit (family : ∀ s, RadialShooting.Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 2 < m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s,
      let E := fun r => |powerSource p (a.v r)-Real.exp ((family s).v r)|+
        |powerSource q (a.u r)-Real.exp ((family s).u r)|
      IntegrableOn (fun r => radialSourceWeight r*E r) (Ioi 0) ∧
        (∫ r in Ioi 0,radialSourceWeight r*E r) ≤ ε := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hdec₁⟩ := finite_power_uniform_source_decay family hl hu
    (show 0 ≤ m by linarith) hA hB
  obtain ⟨C₂,hC₂,hdec₂⟩ := entire_uniform_source_decay family hl hu
    (show 0 ≤ m by linarith) hA hB
  let g := fun r : ℝ => (C₁+C₂)*(1+r)^(-m)
  have hg : IntegrableOn (fun r => radialSourceWeight r*g r) (Ioi 0) :=
    radial_source_decay_integrable hm (add_nonneg hC₁.le hC₂.le)
  obtain ⟨R,η,hR,hη,hsmall⟩ := weighted_small_of_compact hg hε
  let S := |l|+|u|
  have hS : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨δ₂,K,hδ₂,hK,hlocal⟩ := finite_power_local_source_bound S R hS (zero_le_one.trans hR)
  let δ := min δ₁ (min δ₂ (η/(2*K)))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (div_pos hη (by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro p q s hp hq hpd hqd hs a
  dsimp only
  let E := fun r => |powerSource p (a.v r)-Real.exp ((family s).v r)|+
    |powerSource q (a.u r)-Real.exp ((family s).u r)|
  have hpd₁ : 1/p ≤ δ₁ := hpd.trans (min_le_left _ _)
  have hqd₁ : 1/q ≤ δ₁ := hqd.trans (min_le_left _ _)
  have hpd₂ : 1/p ≤ δ₂ := hpd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqd₂ : 1/q ≤ δ₂ := hqd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrate : K*(1/p+1/q) ≤ η := by
    have hp' := hpd.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hq' := hqd.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      _ ≤ K*(η/(2*K)+η/(2*K)) := mul_le_mul_of_nonneg_left (add_le_add hp' hq') hK.le
      _ = η := by field_simp; ring
  have hsS : |s| ≤ S := by
    apply abs_le.mpr
    constructor <;> dsimp [S] <;> linarith [hs.1,hs.2,neg_abs_le l,le_abs_self u,abs_nonneg l,abs_nonneg u]
  apply hsmall E
  · exact (((powerSource_continuous hp).comp_continuousOn a.equation_v.continuous).sub
      (Real.continuous_exp.comp_continuousOn (family s).equation_v.continuous)).abs.add
      (((powerSource_continuous hq).comp_continuousOn a.equation_u.continuous).sub
        (Real.continuous_exp.comp_continuousOn (family s).equation_u.continuous)).abs
  · intro t ht; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro t ht
    have h1 := hdec₁ p q s hp hq hpd₁ hqd₁ hs a t ht.le
    have h2 := hdec₂ s hs t ht.le
    have h3 : |powerSource p (a.v t)-Real.exp ((family s).v t)| ≤
        powerSource p (a.v t)+Real.exp ((family s).v t) := by
      apply abs_le.mpr
      constructor <;> linarith [powerSource_nonneg p (a.v t),Real.exp_pos ((family s).v t)]
    have h4 : |powerSource q (a.u t)-Real.exp ((family s).u t)| ≤
        powerSource q (a.u t)+Real.exp ((family s).u t) := by
      apply abs_le.mpr
      constructor <;> linarith [powerSource_nonneg q (a.u t),Real.exp_pos ((family s).u t)]
    dsimp [E,g]; nlinarith
  · intro t ht
    exact (hlocal p q s hp hq hpd₂ hqd₂ hsS a (family s) t ht).trans hrate

end RadialPower

#print axioms RadialPower.finite_power_weighted_source_limit
