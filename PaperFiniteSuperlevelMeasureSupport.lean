import PaperFiniteWeakOpenBound
import PaperFiniteSuperlevelPowerDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem scaled_source_real_ball_tendsto_zero (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hwpos : ∀n,∀x∈D.region,0<w n x)
    (b t : ℕ → ℝ) (hb : ∀n,0<b n) (ht : ∀n,0≤t n)
    (a : closure D.region) (r : ℝ)
    (hsmall : ∀ε>0,∀ᶠn in atTop,∀x∈D.region∩ball (a:Plane) r,
      t n*(w n x)^(b n) ≤ ε) :
    Tendsto (fun n => ((Real.toNNReal (t n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n) :
        FiniteMeasure (closure D.region)) : Measure (closure D.region)).real (ball a r))
      atTop (𝓝 0) := by
  let A := D.region∩ball (a:Plane) r
  have hAm : MeasurableSet A := D.isOpen.measurableSet.inter measurableSet_ball
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr
    ((D.compact.isBounded.subset (inter_subset_left.trans subset_closure)).measure_lt_top.ne)
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun _ => hε.trans_le measureReal_nonneg
  · intro ε hε
    have hd : 0<volume.real A+1 := by positivity
    filter_upwards [hsmall (ε/(volume.real A+1)) (div_pos hε hd)] with n hn
    rw [scaled_domain_power_real_ball D (hw n) (hwpos n) (hb n) (ht n),←integral_const_mul]
    have hi := integral_mono_ae
      (((domain_positive_power_integrable D (hw n) (hb n)).mono_set inter_subset_left).const_mul (t n))
      (integrable_const (ε/(volume.real A+1)))
      ((ae_restrict_mem hAm).mono fun x hx=>hn x hx)
    have hv : volume.real A*(ε/(volume.real A+1))<ε := by
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ hd).mpr
      nlinarith
    exact hi.trans_lt (by simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,A] using hv)

/-- Uniform decay on closed-domain compact sets off a finite set forces
every finite weak source limit to be supported on precisely that set or a subset. -/
theorem scaled_source_limit_support_finite (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hwpos : ∀n,∀x∈D.region,0<w n x)
    (b t : ℕ → ℝ) (hb : ∀n,0<b n) (ht : ∀n,0≤t n)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => Real.toNNReal (t n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n)) atTop (𝓝 μ))
    (F : Finset (closure D.region))
    (hsmall : ∀K:Set Plane,IsCompact K → K⊆closure D.region →
      (∀a∈F,(a:Plane)∉K) → ∀ε>0,∀ᶠn in atTop,∀x∈K∩D.region,
        t n*(w n x)^(b n) ≤ ε) :
    (μ : Measure (closure D.region)).support ⊆ (F:Set (closure D.region)) := by
  classical
  intro a ha
  by_contra haf
  let T : Set Plane := Subtype.val '' (F:Set (closure D.region))
  have hTc : IsClosed T := (F.finite_toSet.image _).isClosed
  have haT : (a:Plane)∉T := by
    rintro ⟨z,hz,he⟩
    have : z=a := Subtype.ext he
    exact haf (this ▸ hz)
  obtain ⟨r,hr,hrs⟩ := Metric.isOpen_iff.mp hTc.isOpen_compl (a:Plane) haT
  let K := closure D.region∩closedBall (a:Plane) (r/2)
  have hK : IsCompact K := D.compact.inter_right isClosed_closedBall
  have hKF : ∀z∈F,(z:Plane)∉K := by
    intro z hz hzk
    have hzr : (z:Plane)∈ball (a:Plane) r :=
      mem_ball.mpr ((mem_closedBall.mp hzk.2).trans_lt (by linarith))
    exact hrs hzr ⟨z,hz,rfl⟩
  have hzero := scaled_source_real_ball_tendsto_zero D w hw hwpos b t hb ht a (r/2) (by
    intro ε hε
    filter_upwards [hsmall K hK inter_subset_left hKF ε hε] with n hn x hx
    exact hn x ⟨⟨subset_closure hx.1,ball_subset_closedBall hx.2⟩,hx.1⟩)
  have hz := finite_weak_open_null hweak isOpen_ball hzero
  exact (Measure.notMem_support_iff_exists.mpr
    ⟨ball a (r/2),ball_mem_nhds a (half_pos hr),hz⟩) ha

end PlanarArxiv.Concentration
