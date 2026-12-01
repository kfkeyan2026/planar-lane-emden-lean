import DiskRadialFamilyJointC2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem pairC2Distance_value_le {p q s m n t : ℝ} (a : Solution p q s) (b : Solution m n t)
    (x : RadialLaplacian.Plane) :
    |b.u ‖x‖-a.u ‖x‖|+|b.v ‖x‖-a.v ‖x‖| ≤ pairC2Distance a b x := by
  unfold pairC2Distance
  linarith [norm_nonneg (fderiv ℝ (fun y : RadialLaplacian.Plane => b.u ‖y‖) x-fderiv ℝ (fun y : RadialLaplacian.Plane => a.u ‖y‖) x),
    norm_nonneg (fderiv ℝ (fun y : RadialLaplacian.Plane => b.v ‖y‖) x-fderiv ℝ (fun y : RadialLaplacian.Plane => a.v ‖y‖) x),
    norm_nonneg (fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.u ‖y‖)) x-fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.u ‖y‖)) x),
    norm_nonneg (fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.v ‖y‖)) x-fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.v ‖y‖)) x)]

theorem shooting_family_C2_continuousAt {α : Type*} [TopologicalSpace α]
    {p q s : α → ℝ} (hp : ∀ z, 1 < p z) (hq : ∀ z, 1 < q z)
    (family : ∀ z, Solution (p z) (q z) (s z)) {z₀ : α}
    (hcp : ContinuousAt p z₀) (hcq : ContinuousAt q z₀) (hcs : ContinuousAt s z₀)
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ R →
      pairC2Distance (family z₀) (family z) x < ε := by
  obtain ⟨δ,hδ,C,hC,hbound⟩ := shooting_joint_C2_lipschitz (hp z₀) (hq z₀) (family z₀) hR
  let D := fun z => parameterDistance (p z₀) (q z₀) (s z₀) (p z) (q z) (s z)
  have hDc : ContinuousAt D z₀ :=
    (((hcp.sub continuousAt_const).abs).add ((hcq.sub continuousAt_const).abs)).add ((hcs.sub continuousAt_const).abs)
  have hD0 : D z₀=0 := by simp [D,parameterDistance]
  intro ε hε
  have hnear := hDc.eventually (Iio_mem_nhds (show D z₀ < min δ (ε/C) by
    rw [hD0]; exact lt_min hδ (div_pos hε hC)))
  filter_upwards [hnear] with z hz
  intro x hx
  have hh := hbound (p z) (q z) (s z) (family z) (hp z) (hq z) (hz.trans_le (min_le_left _ _)) x hx
  have hsmall := (lt_div_iff₀ hC).mp (hz.trans_le (min_le_right _ _))
  exact hh.trans_lt (by simpa only [mul_comm] using hsmall)

theorem shooting_family_value_continuousAt {α : Type*} [TopologicalSpace α]
    {p q s : α → ℝ} (hp : ∀ z, 1 < p z) (hq : ∀ z, 1 < q z)
    (family : ∀ z, Solution (p z) (q z) (s z)) {z₀ : α}
    (hcp : ContinuousAt p z₀) (hcq : ContinuousAt q z₀) (hcs : ContinuousAt s z₀)
    {r : ℝ} (hr : 0 ≤ r) :
    ContinuousAt (fun z => (family z).u r) z₀ ∧ ContinuousAt (fun z => (family z).v r) z₀ := by
  let e : RadialLaplacian.Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hn : ‖r • e‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,he,mul_one]
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in 𝓝 z₀,
      |(family z).u r-(family z₀).u r|+|(family z).v r-(family z₀).v r| < ε := by
    filter_upwards [shooting_family_C2_continuousAt hp hq family hcp hcq hcs hr ε hε] with z hz
    have hv := pairC2Distance_value_le (family z₀) (family z) (r • e)
    rw [hn] at hv
    exact hv.trans_lt (hz (r • e) hn.le)
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with z hz
    rw [Real.dist_eq]
    linarith [abs_nonneg ((family z).v r-(family z₀).v r)]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with z hz
    rw [Real.dist_eq]
    linarith [abs_nonneg ((family z).u r-(family z₀).u r)]

/-- A uniquely selected positive zero varies continuously under pointwise
parameter continuity and strict monotonicity of the genuine defining function. -/
theorem monotone_zero_continuousAt {α : Type*} [TopologicalSpace α]
    {F : α → ℝ → ℝ} {Z : α → ℝ} {z₀ : α}
    (hZ : ∀ z, 0 < Z z ∧ F z (Z z)=0)
    (hmono : ∀ z, StrictMonoOn (F z) (Ioi 0))
    (hcont : ∀ r > 0, ContinuousAt (fun z => F z r) z₀) : ContinuousAt Z z₀ := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := max (Z z₀/2) (Z z₀-ε/2)
  let b := Z z₀+ε/2
  have ha0 : 0 < a := lt_of_lt_of_le (by linarith [(hZ z₀).1]) (le_max_left _ _)
  have haz : a < Z z₀ := max_lt (by linarith [(hZ z₀).1]) (by linarith)
  have hzb : Z z₀ < b := by dsimp [b]; linarith
  have hb0 : 0 < b := (hZ z₀).1.trans hzb
  have hfa : F z₀ a < 0 := by
    have hh := hmono z₀ ha0 (hZ z₀).1 haz
    simpa only [(hZ z₀).2] using hh
  have hfb : 0 < F z₀ b := by
    have hh := hmono z₀ (hZ z₀).1 hb0 hzb
    simpa only [(hZ z₀).2] using hh
  have hnearA := (hcont a ha0).eventually (Iio_mem_nhds hfa)
  have hnearB := (hcont b hb0).eventually (Ioi_mem_nhds hfb)
  filter_upwards [hnearA,hnearB] with z hza hzb'
  have haZ : a < Z z := by
    by_contra hnot
    have hh := (hmono z).monotoneOn (hZ z).1 ha0 (le_of_not_gt hnot)
    rw [(hZ z).2] at hh
    exact (not_lt_of_ge hh) hza
  have hZb : Z z < b := by
    by_contra hnot
    have hh := (hmono z).monotoneOn hb0 (hZ z).1 (le_of_not_gt hnot)
    rw [(hZ z).2] at hh
    exact (not_lt_of_ge hh) hzb'
  rw [Real.dist_eq,abs_lt]
  have halower : Z z₀-ε/2 ≤ a := le_max_right _ _
  dsimp [b] at hZb
  constructor <;> linarith

end DiskRadialFamily
#print axioms DiskRadialFamily.shooting_family_C2_continuousAt
#print axioms DiskRadialFamily.shooting_family_value_continuousAt
#print axioms DiskRadialFamily.monotone_zero_continuousAt
