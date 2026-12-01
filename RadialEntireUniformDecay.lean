import FinitePowerLogGrowth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem entire_uniform_source_decay (family : ∀ s, Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 0 ≤ m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc l u, ∀ r ≥ 0,
      Real.exp ((family s).u r)+Real.exp ((family s).v r) ≤ C*(1+r)^(-m) := by
  obtain ⟨R,hR,hflux⟩ := exists_uniform_entire_flux family hl hu hA hB
  let A := |l|+|u|
  let B := A+m*Real.log R
  let D := 2*Real.exp B
  have hAnonneg : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hAB : A ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (mul_nonneg hm (Real.log_nonneg hR))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D*(2:ℝ)^m,mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro s hs r hr
  have hsA : s ≤ A := by dsimp [A]; linarith [hs.2,le_abs_self u,abs_nonneg l]
  have hcentU : ∀ t ≥ 0, (family s).u t ≤ A := fun t ht =>
    ((family s).decrease_and_tendsto.2.2.1 t ht).1.trans hsA
  have hcentV : ∀ t ≥ 0, (family s).v t ≤ A := fun t ht =>
    ((family s).decrease_and_tendsto.2.2.1 t ht).2.trans hAnonneg
  have hf := hflux s hs
  have hlogU : ∀ t ≥ 1, (family s).u t ≤ B-m*Real.log t := fun t ht =>
    (family s).equation_u.log_upper_of_negative_flux
      (fun x _ => neg_nonpos.mpr (Real.exp_pos _).le) hcentU hm hR hf.1.le ht
  have hlogV : ∀ t ≥ 1, (family s).v t ≤ B-m*Real.log t := fun t ht =>
    (family s).equation_v.log_upper_of_negative_flux
      (fun x _ => neg_nonpos.mpr (Real.exp_pos _).le) hcentV hm hR hf.2.le ht
  apply one_add_power_tail_bound hD.le hm
    (f := fun t => Real.exp ((family s).u t)+Real.exp ((family s).v t))
    (fun t ht => ?_) (fun t ht => ?_) r hr
  · have hu' := Real.exp_le_exp.mpr ((hcentU t ht).trans hAB)
    have hv' := Real.exp_le_exp.mpr ((hcentV t ht).trans hAB)
    dsimp [D]; linarith
  · have htpos : 0 < t := zero_lt_one.trans_le ht
    have he : Real.exp (B-m*Real.log t)=Real.exp B*t^(-m) := by
      rw [Real.rpow_def_of_pos htpos,←Real.exp_add]
      congr 1; ring
    have hu' := Real.exp_le_exp.mpr (hlogU t ht)
    have hv' := Real.exp_le_exp.mpr (hlogV t ht)
    rw [he] at hu' hv'
    dsimp [D]; nlinarith

end RadialShooting

#print axioms RadialShooting.entire_uniform_source_decay
