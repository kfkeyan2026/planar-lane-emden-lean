import DiskRadialFamilyAbstractContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

abbrev Exponents := {z : ℝ × ℝ // 1 < z.1 ∧ 1 < z.2}
def exponentP (z : Exponents) : ℝ := z.1.1
def exponentQ (z : Exponents) : ℝ := z.1.2

theorem continuous_exponentP : Continuous exponentP := continuous_fst.comp continuous_subtype_val
theorem continuous_exponentQ : Continuous exponentQ := continuous_snd.comp continuous_subtype_val

def shooting (z : Exponents) (s : ℝ) : Solution (exponentP z) (exponentQ z) s :=
  globalSolution (exponentP z) (exponentQ z) s z.2.1 z.2.2

def zeroRadiusU (z : Exponents) (s : ℝ) : ℝ := shootingRadiusU (shooting z) s
def zeroRadiusV (z : Exponents) (s : ℝ) : ℝ := shootingRadiusV (shooting z) s

theorem zero_radii_joint_continuousAt {α : Type*} [TopologicalSpace α]
    {z : α → Exponents} {s : α → ℝ} {a₀ : α} (hs : ∀ a, 0 < s a)
    (hcz : ContinuousAt z a₀) (hcs : ContinuousAt s a₀) :
    ContinuousAt (fun a => zeroRadiusU (z a) (s a)) a₀ ∧
    ContinuousAt (fun a => zeroRadiusV (z a) (s a)) a₀ := by
  have hc (r : ℝ) (hr : 0 ≤ r) := shooting_family_value_continuousAt
    (fun a => (z a).2.1) (fun a => (z a).2.2) (fun a => shooting (z a) (s a))
    (continuous_exponentP.continuousAt.comp hcz) (continuous_exponentQ.continuousAt.comp hcz) hcs hr
  constructor
  · apply monotone_zero_continuousAt (F:=fun a r => -(shooting (z a) (s a)).u r)
    · intro a
      simp only [zeroRadiusU,shootingRadiusU,dif_pos (hs a)]
      have hh := radiusU_spec (shooting (z a) (s a)) (hs a)
      exact ⟨hh.1,by rw [hh.2.1,neg_zero]⟩
    · intro a r hr t ht hrt
      change 0 < r at hr
      change 0 < t at ht
      have hh := ((shooting (z a) (s a)).strict_and_limits (hs a)).1
        (le_of_lt hr) (le_of_lt ht) hrt
      exact neg_lt_neg hh
    · exact fun r hr => (hc r hr.le).1.neg
  · apply monotone_zero_continuousAt (F:=fun a r => -(shooting (z a) (s a)).v r)
    · intro a
      simp only [zeroRadiusV,shootingRadiusV,dif_pos (hs a)]
      have hh := radiusV_spec (shooting (z a) (s a)) (hs a)
      exact ⟨hh.1,by rw [hh.2.1,neg_zero]⟩
    · intro a r hr t ht hrt
      change 0 < r at hr
      change 0 < t at ht
      have hh := ((shooting (z a) (s a)).strict_and_limits (hs a)).2.1
        (le_of_lt hr) (le_of_lt ht) hrt
      exact neg_lt_neg hh
    · exact fun r hr => (hc r hr.le).2.neg

def selectedParameter (z : Exponents) : ℝ :=
  (simultaneous_zero_exists_unique (shooting z) z.2.1 z.2.2).choose

def selectedRadius (z : Exponents) : ℝ :=
  (simultaneous_zero_exists_unique (shooting z) z.2.1 z.2.2).choose_spec.2.choose

theorem selected_parameter_pos (z : Exponents) : 0 < selectedParameter z :=
  (simultaneous_zero_exists_unique (shooting z) z.2.1 z.2.2).choose_spec.1

theorem selected_radius_spec (z : Exponents) :
    0 < selectedRadius z ∧ (shooting z (selectedParameter z)).u (selectedRadius z)=0 ∧
      (shooting z (selectedParameter z)).v (selectedRadius z)=0 ∧
      (∀ r ∈ Ico 0 (selectedRadius z),
        0 < (shooting z (selectedParameter z)).u r ∧ 0 < (shooting z (selectedParameter z)).v r) ∧
      (∀ t > 0, ∀ T > 0, (shooting z t).u T=0 → (shooting z t).v T=0 →
        t=selectedParameter z ∧ T=selectedRadius z) :=
  (simultaneous_zero_exists_unique (shooting z) z.2.1 z.2.2).choose_spec.2.choose_spec

theorem selected_radius_eq (z : Exponents) :
    zeroRadiusU z (selectedParameter z)=selectedRadius z ∧
      zeroRadiusV z (selectedParameter z)=selectedRadius z := by
  have hh := selected_radius_spec z
  simp only [zeroRadiusU,zeroRadiusV,shootingRadiusU,shootingRadiusV,dif_pos (selected_parameter_pos z)]
  exact ⟨((radiusU_spec (shooting z (selectedParameter z)) (selected_parameter_pos z)).2.2.1
      _ hh.1.le hh.2.1).symm,
    ((radiusV_spec (shooting z (selectedParameter z)) (selected_parameter_pos z)).2.2.1
      _ hh.1.le hh.2.2.1).symm⟩

theorem continuous_selectedParameter : Continuous selectedParameter := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply monotone_zero_continuousAt (F:=fun z s => zeroRadiusU z s-zeroRadiusV z s)
  · intro w
    exact ⟨selected_parameter_pos w,by rw [(selected_radius_eq w).1,(selected_radius_eq w).2,sub_self]⟩
  · intro w
    exact shooting_radius_difference_strict (shooting w) (lt_trans zero_lt_one w.2.1) (lt_trans zero_lt_one w.2.2)
  · intro r hr
    have hh := zero_radii_joint_continuousAt (z:=id) (s:=fun _ => r) (a₀:=z)
      (fun _ => hr) continuousAt_id continuousAt_const
    exact hh.1.sub hh.2

theorem continuous_selectedRadius : Continuous selectedRadius := by
  have he : selectedRadius=(fun z => zeroRadiusU z (selectedParameter z)) :=
    funext (fun z => (selected_radius_eq z).1.symm)
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (zero_radii_joint_continuousAt (z:=id) selected_parameter_pos
    continuousAt_id continuous_selectedParameter.continuousAt).1

theorem continuous_scaling_exponents :
    Continuous (fun z : Exponents => scalingAlpha (exponentP z) (exponentQ z)) ∧
    Continuous (fun z : Exponents => scalingBeta (exponentP z) (exponentQ z)) := by
  have hd : ∀ z : Exponents, exponentP z*exponentQ z-1 ≠ 0 := by
    intro z
    have hp : 1 < exponentP z := z.2.1
    have hq : 1 < exponentQ z := z.2.2
    nlinarith
  exact ⟨(continuous_const.mul (continuous_exponentP.add continuous_const)).div
      ((continuous_exponentP.mul continuous_exponentQ).sub continuous_const) hd,
    (continuous_const.mul (continuous_exponentQ.add continuous_const)).div
      ((continuous_exponentP.mul continuous_exponentQ).sub continuous_const) hd⟩

def selectedAmplitudeU (z : Exponents) : ℝ := selectedRadius z^(scalingAlpha (exponentP z) (exponentQ z))
def selectedAmplitudeV (z : Exponents) : ℝ := selectedRadius z^(scalingBeta (exponentP z) (exponentQ z))

theorem continuous_selected_amplitudes : Continuous selectedAmplitudeU ∧ Continuous selectedAmplitudeV :=
  ⟨continuous_selectedRadius.rpow continuous_scaling_exponents.1 (fun z => Or.inl (selected_radius_spec z).1.ne'),
    continuous_selectedRadius.rpow continuous_scaling_exponents.2 (fun z => Or.inl (selected_radius_spec z).1.ne')⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.zero_radii_joint_continuousAt
#print axioms DiskRadialFamily.continuous_selectedParameter
#print axioms DiskRadialFamily.continuous_selectedRadius
#print axioms DiskRadialFamily.continuous_selected_amplitudes

