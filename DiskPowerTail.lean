import DiskSolutionComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

lemma disk_ball_area {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0:Plane) r) = Real.pi*r^2 := by
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) (0:Plane) r]
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal,hr,Real.pi_pos.le,mul_comm]

lemma disk_power_integrable {w : Plane → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ContinuousOn w (Metric.closedBall (0:Plane) 1)) :
    IntegrableOn (fun x => (w x)^a) (Metric.ball (0:Plane) 1) :=
  ((hc.rpow_const (fun _ _ => Or.inr ha.le)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

lemma power_tail_bound_from_pointwise_bounds {w : Plane → ℝ} {a ε A B : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) (hB : 0 < B)
    (hc : ContinuousOn w (Metric.closedBall (0:Plane) 1))
    (hnonneg : ∀ x ∈ Metric.ball (0:Plane) 1, 0 ≤ w x)
    (hinner : ∀ x ∈ Metric.ball (0:Plane) (ε/2), B ≤ w x)
    (houter : ∀ x ∈ Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, w x ≤ A) :
    0 < (∫ x in Metric.ball (0:Plane) 1, (w x)^a) ∧
    (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, (w x)^a) /
      (∫ x in Metric.ball (0:Plane) 1, (w x)^a) ≤ 4/ε^2*(A/B)^a := by
  have he2 : 0 < ε/2 := by linarith
  have hi := disk_power_integrable ha hc
  have hsub : Metric.ball (0:Plane) (ε/2) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by linarith)
  have hconst (c : ℝ) : IntegrableOn (fun _ : Plane => c) (Metric.ball (0:Plane) 1) :=
    ((continuousOn_const : ContinuousOn (fun _ : Plane => c) (Metric.closedBall 0 1)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hlow : Real.pi*(ε/2)^2*B^a ≤ ∫ x in Metric.ball (0:Plane) 1, (w x)^a := by
    calc
      Real.pi*(ε/2)^2*B^a = ∫ _x in Metric.ball (0:Plane) (ε/2), B^a := by
        rw [setIntegral_const,disk_ball_area he2.le]; rfl
      _ ≤ ∫ x in Metric.ball (0:Plane) (ε/2), (w x)^a := by
        apply setIntegral_mono_on ((hconst (B^a)).mono_set hsub) (hi.mono_set hsub) Metric.isOpen_ball.measurableSet
        intro x hx
        exact Real.rpow_le_rpow hB.le (hinner x hx) ha.le
      _ ≤ ∫ x in Metric.ball (0:Plane) 1, (w x)^a := by
        apply setIntegral_mono_set hi
        · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
          exact Real.rpow_nonneg (hnonneg x hx) _
        · exact Eventually.of_forall hsub
  have hpos : 0 < Real.pi*(ε/2)^2*B^a := by positivity
  have hmass := hpos.trans_le hlow
  have htail : (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, (w x)^a) ≤ Real.pi*A^a := by
    calc
      _ ≤ ∫ _x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, A^a := by
        apply setIntegral_mono_on (hi.mono_set sdiff_subset) ((hconst (A^a)).mono_set sdiff_subset)
          (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
        intro x hx
        exact Real.rpow_le_rpow (hnonneg x hx.1) (houter x hx) ha.le
      _ ≤ ∫ _x in Metric.ball (0:Plane) 1, A^a := by
        apply setIntegral_mono_set (hconst (A^a)) (Eventually.of_forall (fun _ => (Real.rpow_pos_of_pos hA a).le))
        exact Eventually.of_forall sdiff_subset
      _ = Real.pi*A^a := by rw [setIntegral_const,disk_ball_area (by norm_num)]; simp
  refine ⟨hmass,?_⟩
  calc
    _ ≤ (Real.pi*A^a)/(∫ x in Metric.ball (0:Plane) 1, (w x)^a) :=
      div_le_div_of_nonneg_right htail hmass.le
    _ ≤ (Real.pi*A^a)/(Real.pi*(ε/2)^2*B^a) :=
      div_le_div_of_nonneg_left (by positivity) hpos hlow
    _ = 4/ε^2*(A/B)^a := by
      rw [Real.div_rpow hA.le hB.le]
      have hBa : B^a ≠ 0 := (Real.rpow_pos_of_pos hB a).ne'
      field_simp
      ring

noncomputable def diskTailRatio (ε : ℝ) : ℝ := (1-ε^2)/(1-ε^2/4)

lemma diskTailRatio_range {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < diskTailRatio ε ∧ diskTailRatio ε < 1 := by
  have hεsq : 0 < ε^2 := sq_pos_of_pos hε
  have hεsq1 : ε^2 < 1 := by nlinarith
  have hden : 0 < 1-ε^2/4 := by linarith
  exact ⟨div_pos (by linarith) hden,(div_lt_one hden).2 (by linarith)⟩

/-- The exact planar tail estimate from the genuine coupled PDE, valid
for every positive density exponent a, including both source and energy powers. -/
theorem Solution.disk_power_tail_u {p q a ε : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    0 < (∫ x in Metric.ball (0:Plane) 1, (s.u x)^a) ∧
    (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, (s.u x)^a) /
      (∫ x in Metric.ball (0:Plane) 1, (s.u x)^a) ≤ 4/ε^2*(diskTailRatio ε)^a := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have he2 : 0 < ε/2 := by linarith
  have he21 : ε/2 < 1 := by linarith
  have hA := rayProfile_positive he s.positive_u (show ε ∈ Ioo 0 1 from ⟨hε,hε1⟩)
  have hB := rayProfile_positive he s.positive_u (show ε/2 ∈ Ioo 0 1 from ⟨he2,he21⟩)
  have hanti := s.disk_profile_antitone_u hru hrv he
  have hbound := power_tail_bound_from_pointwise_bounds ha hε hε1 hA hB
    (by simpa only [unitDisk_closure] using s.continuous_u)
    (fun x hx => (s.positive_u x hx).le) (fun x hx => ?_) (fun x hx => ?_)
  · refine ⟨hbound.1,hbound.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (div_nonneg hA.le hB.le) _ ha.le
    have h := (s.disk_boundary_ratio_u hp hru hrv he he2 (by linarith) hε1).1
    have heq : (ε/2)^2 = ε^2/4 := by ring
    simpa only [diskTailRatio,heq] using h
  · have hxn : ‖x‖ < ε/2 := by simpa [Metric.mem_ball,dist_zero_right] using hx
    have hx1 : x ∈ Metric.ball (0:Plane) 1 := by
      simpa [Metric.mem_ball,dist_zero_right] using hxn.trans he21
    rw [radial_eq_rayProfile hru he hx1]
    exact hanti ⟨norm_nonneg x,(hxn.trans he21).le⟩ ⟨he2.le,he21.le⟩ hxn.le
  · have hx1 := hx.1
    have hxn : ‖x‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hx1
    have hεx : ε ≤ ‖x‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hx.2
    rw [radial_eq_rayProfile hru he hx1]
    exact hanti ⟨hε.le,hε1.le⟩ ⟨norm_nonneg x,hxn.le⟩ hεx

theorem Solution.disk_power_tail_v {p q a ε : ℝ} (s : Solution unitDisk p q)
    (hq : 0 ≤ q) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    0 < (∫ x in Metric.ball (0:Plane) 1, (s.v x)^a) ∧
    (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, (s.v x)^a) /
      (∫ x in Metric.ball (0:Plane) 1, (s.v x)^a) ≤ 4/ε^2*(diskTailRatio ε)^a :=
  s.exchange.disk_power_tail_u hq ha hε hε1 hrv hru

end PlanarPDE

#print axioms PlanarPDE.power_tail_bound_from_pointwise_bounds
#print axioms PlanarPDE.Solution.disk_power_tail_u
#print axioms PlanarPDE.Solution.disk_power_tail_v
