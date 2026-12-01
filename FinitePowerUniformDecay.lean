import RadialUniformLogTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- Uniform whole-half-line source decay for the actual finite-power
family. The strict exponent margin is supplied by the endpoint masses. -/
theorem finite_power_uniform_source_decay (family : ∀ s, RadialShooting.Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 0 ≤ m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s, ∀ r ≥ 0,
      powerSource p (a.v r)+powerSource q (a.u r) ≤ C*(1+r)^(-m) := by
  obtain ⟨R,δ,hR,hδ,hflux⟩ := finite_power_uniform_supercritical_flux family hl hu hA hB
  let A := |l|+|u|
  let B := A+m*Real.log R
  let D := 2*Real.exp B
  have hAnonneg : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hAB : A ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (mul_nonneg hm (Real.log_nonneg hR))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨δ,D*(2:ℝ)^m,hδ,mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro p q s hp hq hpd hqd hs a r hr
  have hsA : s ≤ A := by dsimp [A]; linarith [hs.2,le_abs_self u,abs_nonneg l]
  have hcentU : ∀ t ≥ 0, a.u t ≤ A := fun t ht => (a.central_bounds t ht).1.trans hsA
  have hcentV : ∀ t ≥ 0, a.v t ≤ A := fun t ht => (a.central_bounds t ht).2.trans hAnonneg
  have hf := hflux p q s hp hq hpd hqd hs a
  have hlogU : ∀ t ≥ 1, a.u t ≤ B-m*Real.log t := by
    intro t ht
    exact a.equation_u.log_upper_of_negative_flux
      (fun x _ => neg_nonpos.mpr (powerSource_nonneg p (a.v x))) hcentU hm hR hf.1.le ht
  have hlogV : ∀ t ≥ 1, a.v t ≤ B-m*Real.log t := by
    intro t ht
    exact a.equation_v.log_upper_of_negative_flux
      (fun x _ => neg_nonpos.mpr (powerSource_nonneg q (a.u x))) hcentV hm hR hf.2.le ht
  apply one_add_power_tail_bound hD.le hm (f := fun t => powerSource p (a.v t)+powerSource q (a.u t))
    (fun t ht => ?_) (fun t ht => ?_) r hr
  · have hu' : powerSource p (a.v t) ≤ Real.exp B :=
      (powerSource_le_exp hp _).trans (Real.exp_le_exp.mpr ((hcentV t ht).trans hAB))
    have hv' : powerSource q (a.u t) ≤ Real.exp B :=
      (powerSource_le_exp hq _).trans (Real.exp_le_exp.mpr ((hcentU t ht).trans hAB))
    dsimp [D]; linarith
  · have htpos : 0 < t := zero_lt_one.trans_le ht
    have he : Real.exp (B-m*Real.log t)=Real.exp B*t^(-m) := by
      rw [Real.rpow_def_of_pos htpos,←Real.exp_add]
      congr 1; ring
    have hu' := (powerSource_le_exp hp (a.v t)).trans (Real.exp_le_exp.mpr (hlogV t ht))
    have hv' := (powerSource_le_exp hq (a.u t)).trans (Real.exp_le_exp.mpr (hlogU t ht))
    rw [he] at hu' hv'
    dsimp [D]; nlinarith

end RadialPower

#print axioms RadialPower.finite_power_uniform_source_decay
