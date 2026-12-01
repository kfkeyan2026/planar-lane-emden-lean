import PaperMulticoreTruncatedSources

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem peakSourceTail_eq_truncated {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (ξ : ℕ→Plane) (r : ℝ) (n : ℕ)
    (hb : ∀y∈ball (0:Plane) (r/peakScale Z ξ n),
      0≤1+peakNormalizedV Z ξ n y/p n ∧ 0≤1+peakNormalizedU Z ξ n y/q n) (K : ℝ) :
    peakSourceTail Z ξ r n K=
      ∫y in (closedBall (0:Plane) K)ᶜ,peakSourceU Z ξ r n y+peakSourceV Z ξ r n y := by
  let F := fun y:Plane=>(1+peakNormalizedV Z ξ n y/p n)^(p n)+
    (1+peakNormalizedU Z ξ n y/q n)^(q n)
  have he : (fun y=>peakSourceU Z ξ r n y+peakSourceV Z ξ r n y)=
      (ball (0:Plane) (r/peakScale Z ξ n)).indicator F := by
    funext y
    by_cases hy : y∈ball (0:Plane) (r/peakScale Z ξ n)
    · simp only [peakSourceU,peakSourceV,indicator_of_mem hy,RadialPower.powerSource,
        max_eq_left (hb y hy).1,max_eq_left (hb y hy).2,F]
    · simp only [peakSourceU,peakSourceV,indicator_of_notMem hy,add_zero]
  rw [he,integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball]
  have hs : ball (0:Plane) (r/peakScale Z ξ n)∩(closedBall (0:Plane) K)ᶜ=
      {y:Plane | K<‖y‖ ∧ ‖y‖<r/peakScale Z ξ n} := by
    ext y
    simp only [mem_inter_iff,mem_ball,mem_compl_iff,mem_closedBall,dist_zero_right,not_le,mem_ofPred_eq]
    exact and_comm
  rw [hs]
  rfl

theorem extended_tightness_of_eventual_antitone (F : ℕ→ℝ→ℝ)
    (ha : ∀ᶠn in atTop,Antitone (F n))
    (ht : ∀ε>0,∃K≥1,∀ᶠn in atTop,F n K≤ε) :
    Tendsto (fun K=>Filter.limsup (fun n=>ENNReal.ofReal (F n K)) atTop) atTop (𝓝 0) := by
  let G := fun K=>Filter.limsup (fun n=>ENNReal.ofReal (F n K)) atTop
  have hanti : Antitone G := by
    intro K R hKR
    apply limsup_le_limsup
    · exact ha.mono fun n hn=>ENNReal.ofReal_le_ofReal (hn hKR)
    all_goals isBoundedDefault
  apply (ENNReal.tendsto_atTop_zero_iff_le_of_antitone hanti).mpr
  intro ε hε
  by_cases htop : ε=⊤
  · exact ⟨0,by rw [htop]; exact le_top⟩
  have he : 0<ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨K,_hK,hbound⟩ := ht ε.toReal he
  refine ⟨K,?_⟩
  have hh : G K≤ENNReal.ofReal ε.toReal := limsup_le_of_le (by isBoundedDefault)
    (hbound.mono fun _ hn=>ENNReal.ofReal_le_ofReal hn)
  simpa only [ENNReal.ofReal_toReal htop] using hh

/-- Full-sequence ordinary source tightness in the exact extended-real
limsup formulation of the manuscript. -/
theorem actual_v_peak_full_extended_tightness (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    Tendsto (fun K=>Filter.limsup (fun n=>ENNReal.ofReal (peakSourceTail Z ξ (R/2) n K)) atTop)
      atTop (𝓝 0) := by
  apply extended_tightness_of_eventual_antitone
  · have hbR : closedBall (a:Plane) R⊆D.region :=
      (closedBall_subset_closedBall (by linarith)).trans hball
    obtain ⟨M,hM,hb⟩ := actual_normalized_source_density_bound D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
      ha hR hbR hsep ξ hξ hmax
    obtain ⟨B,hB,hi⟩ := actual_truncated_source_bounds D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
      ha hR hbR hsep ξ hξ hmax
    filter_upwards [hb,hi] with n hn hm K S hKS
    have hbase y (hy:y∈ball (0:Plane) ((R/2)/peakScale Z ξ n)) :=
      hn.2.2 y (ball_subset_closedBall hy)
    rw [peakSourceTail_eq_truncated Z ξ (R/2) n (fun y hy=>⟨(hbase y hy).1.le,(hbase y hy).2.1.le⟩),
      peakSourceTail_eq_truncated Z ξ (R/2) n (fun y hy=>⟨(hbase y hy).1.le,(hbase y hy).2.1.le⟩)]
    apply setIntegral_mono_set (hm.1.add hm.2.1).integrableOn
    · exact Eventually.of_forall fun y=>add_nonneg ((peakSource_nonnegative Z ξ (R/2) n).1 y)
        ((peakSource_nonnegative Z ξ (R/2) n).2 y)
    · exact Eventually.of_forall (compl_subset_compl.mpr (closedBall_subset_closedBall hKS))
  · exact actual_v_peak_full_tightness D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
      ha hR hball hsep ξ hξ hmax

end PlanarArxiv.Multicore
