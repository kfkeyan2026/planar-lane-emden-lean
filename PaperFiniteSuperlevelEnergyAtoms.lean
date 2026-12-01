import PaperPowerBallLimit
import PaperScaledEnergyFlux
import PaperFiniteSuperlevelNormalizedMeasures

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem scaled_energy_atom_equality (D:Domain)
    (p q s:ℕ → ℝ) (hp:∀n,0 < p n) (hq:∀n,0 < q n) (hs:∀n,0 < s n)
    (hst:Tendsto s atTop atTop) (Z:∀n,Solution D (p n) (q n))
    (μ ν:FiniteMeasure (closure D.region))
    (hμ:Tendsto (fun n=>Real.toNNReal (s n) • domainPowerClosureFinite D (Z n).v
      (Z n).continuous_v (p n+1) (by linarith [hp n])) atTop (𝓝 μ))
    (hν:Tendsto (fun n=>Real.toNNReal (s n) • domainPowerClosureFinite D (Z n).u
      (Z n).continuous_u (q n+1) (by linarith [hq n])) atTop (𝓝 ν))
    (F:Finset (closure D.region))
    (hμa:(μ:Measure (closure D.region))=∑a∈F,ENNReal.ofReal ((μ:Measure (closure D.region)).real {a}) • Measure.dirac a)
    (hνa:(ν:Measure (closure D.region))=∑a∈F,ENNReal.ofReal ((ν:Measure (closure D.region)).real {a}) • Measure.dirac a)
    {a:closure D.region} (ha:a∈F) {r:ℝ} (hr:0 < r) (hball:closedBall (a:Plane) r⊆D.region)
    (hsep:∀z∈F,z ≠ a → r < dist z a)
    (hbound:∃M>0,∀ᶠn in atTop,∀θ,
      |s n*(Z n).u (physicalCircle a r θ)| ≤ M ∧
      |s n*(Z n).v (physicalCircle a r θ)| ≤ M ∧ ∀j:Fin 2,
      |s n*coordinatePartial (Z n).u j (physicalCircle a r θ)| ≤ M ∧
      |s n*coordinatePartial (Z n).v j (physicalCircle a r θ)| ≤ M) :
    (μ:Measure (closure D.region)).real {a}=(ν:Measure (closure D.region)).real {a} := by
  have hV := scaled_power_closedBall_limit D (fun n=>(Z n).v) (fun n=>(Z n).continuous_v)
    (fun n=>(Z n).positive_v) (fun n=>p n+1) s (fun n=>by linarith [hp n])
    (fun n=>(hs n).le) hμ F _ hμa ha measureReal_nonneg hr hball hsep
  have hU := scaled_power_closedBall_limit D (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
    (fun n=>(Z n).positive_u) (fun n=>q n+1) s (fun n=>by linarith [hq n])
    (fun n=>(hs n).le) hν F _ hνa ha measureReal_nonneg hr hball hsep
  have hdiff : Tendsto (fun n=>s n*((∫x in closedBall (a:Plane) r,((Z n).u x)^(q n+1))-
      (∫x in closedBall (a:Plane) r,((Z n).v x)^(p n+1)))) atTop
      (𝓝 ((ν:Measure (closure D.region)).real {a}-(μ:Measure (closure D.region)).real {a})) := by
    convert hU.sub hV using 1
    funext n
    ring
  exact (sub_eq_zero.mp (tendsto_nhds_unique hdiff
    (solution_scaled_energy_difference_tendsto_zero D p q hp hq Z s hs hst hr hball hbound))).symm

theorem scaled_power_atom_le_peak_source (D:Domain)
    (w:ℕ → Plane → ℝ) (hw:∀n,ContinuousOn (w n) (closure D.region))
    (hwpos:∀n,∀x∈D.region,0 < w n x) (b s:ℕ → ℝ) (hb:∀n,0 < b n) (hs:∀n,0 ≤ s n)
    {M:ℝ} (hM:∀n,∀x∈D.region,w n x ≤ M)
    (μ α:FiniteMeasure (closure D.region))
    (hμ:Tendsto (fun n=>Real.toNNReal (s n) • domainPowerClosureFinite D (w n)
      (hw n) (b n+1) (by linarith [hb n])) atTop (𝓝 μ))
    (hα:Tendsto (fun n=>Real.toNNReal (s n) • domainPowerClosureFinite D (w n)
      (hw n) (b n) (hb n)) atTop (𝓝 α))
    (F:Finset (closure D.region))
    (hμa:(μ:Measure (closure D.region))=∑a∈F,ENNReal.ofReal ((μ:Measure (closure D.region)).real {a}) • Measure.dirac a)
    (hαa:(α:Measure (closure D.region))=∑a∈F,ENNReal.ofReal ((α:Measure (closure D.region)).real {a}) • Measure.dirac a)
    {a:closure D.region} (ha:a∈F) {r:ℝ} (hr:0 < r) (hball:closedBall (a:Plane) r⊆D.region)
    (hsep:∀z∈F,z ≠ a → r < dist z a) :
    (μ:Measure (closure D.region)).real {a} ≤ M*(α:Measure (closure D.region)).real {a} := by
  have hpow := scaled_power_closedBall_limit D w hw hwpos (fun n=>b n+1) s
    (fun n=>by linarith [hb n]) hs hμ F _ hμa ha measureReal_nonneg hr hball hsep
  have hsrc := scaled_power_closedBall_limit D w hw hwpos b s hb hs hα F _ hαa ha measureReal_nonneg hr hball hsep
  apply le_of_tendsto_of_tendsto hpow (hsrc.const_mul M)
  apply Eventually.of_forall
  intro n
  have hi := integral_mono_ae
    ((domain_positive_power_integrable D (hw n) (by linarith [hb n] : 0 < b n+1)).mono_set hball)
    (((domain_positive_power_integrable D (hw n) (hb n)).mono_set hball).const_mul M) (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      rw [Real.rpow_add_one (hwpos n x (hball hx)).ne']
      exact (mul_le_mul_of_nonneg_left (hM n x (hball hx))
        (Real.rpow_nonneg (hwpos n x (hball hx)).le _)).trans_eq (mul_comm _ _))
  rw [integral_const_mul] at hi
  exact (mul_le_mul_of_nonneg_left hi (hs n)).trans_eq (by ring)

theorem finite_atomic_positive_common_sources {X:Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ α β:FiniteMeasure X) (F:Finset X)
    (hμ:(μ:Measure X)=∑a∈F,ENNReal.ofReal ((μ:Measure X).real {a}) • Measure.dirac a)
    (hmass:0 < (μ:Measure X).real univ) {M:ℝ} (hM:0 ≤ M)
    (hα:∀a∈F,(μ:Measure X).real {a} ≤ M*(α:Measure X).real {a})
    (hβ:∀a∈F,(μ:Measure X).real {a} ≤ M*(β:Measure X).real {a}) :
    ∃a∈F,0 < (α:Measure X).real {a} ∧ 0 < (β:Measure X).real {a} := by
  classical
  have hex : ∃a∈F,0 < (μ:Measure X).real {a} := by
    by_contra! hn
    have hz : (μ:Measure X)=0 := by
      rw [hμ]
      apply Finset.sum_eq_zero
      intro a ha
      rw [le_antisymm (hn a ha) measureReal_nonneg]
      simp
    simp [hz] at hmass
  obtain ⟨a,ha,hpos⟩ := hex
  refine ⟨a,ha,?_,?_⟩
  · by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hM hn
    linarith [hα a ha]
  · by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hM hn
    linarith [hβ a ha]

end PlanarArxiv.Concentration
