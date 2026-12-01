import AllPathSourceRobinNestedCutoff
import RobinMinimumActualSources

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open AllPathSourceRobin NormalizedBoundary

/-- A domain-only sequence of genuine compact interior cutoffs converges
to one pointwise in the domain and approximates every continuous zero
boundary datum uniformly on the full closure. -/
theorem interior_cutoff_sequence (D : Domain) :
    ∃χ : ℕ→Plane→ℝ,
      (∀n,Continuous (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n)⊆D.region ∧
        ∀x,0≤χ n x ∧ χ n x≤1) ∧
      (∀x∈D.region,∀ᶠn in atTop,χ n x=1) ∧
      ∀f : Plane→ℝ,ContinuousOn f (closure D.region) →
        (∀x∈frontier D.region,f x=0) → ∀ε>0,
        ∀ᶠn in atTop,∀x∈closure D.region,|χ n x*f x-f x|≤ε := by
  have hδ (n : ℕ) : (0:ℝ)<1/((n:ℝ)+1) := by positivity
  choose χ hχ hc hs hv hone using fun n => interior_source_cutoff D (hδ n)
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨χ,fun n=>⟨hχ n,hc n,hs n,hv n⟩,?_,?_⟩
  · intro x hx
    have hxnot : x∉frontier D.region := by
      rw [D.isOpen.frontier_eq]
      exact fun h=>h.2 hx
    have hd := (isClosed_frontier.notMem_iff_infDist_pos (domain_frontier_nonempty D)).mp hxnot
    filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    exact hone n x (subset_closure hx) hn.le
  · intro f hf hz ε hε
    let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
    have hfC : Continuous (fun x : closure D.region => f x) :=
      continuousOn_iff_continuous_domRestrict.mp hf
    let K : Set Plane := Subtype.val '' {x : closure D.region | ε≤|f x|}
    have hK : IsCompact K :=
      (isClosed_le continuous_const hfC.abs).isCompact.image continuous_subtype_val
    have hKΩ : K⊆D.region := by
      rintro x ⟨z,hz',rfl⟩
      by_contra hn
      have hxF := mem_frontier_of_not_mem D z.property hn
      have hh := hz z hxF
      change ε≤|f z| at hz'
      rw [hh,abs_zero] at hz'
      exact hε.not_ge hz'
    obtain ⟨d,hd,hsep⟩ := compact_interior_boundary_separation D hK hKΩ
    filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    intro x hx
    by_cases hfx : ε≤|f x|
    · have hKx : x∈K := ⟨⟨x,hx⟩,hfx,rfl⟩
      rw [hone n x hx (hn.le.trans (hsep x hKx)),one_mul,sub_self,abs_zero]
      exact hε.le
    · have habs : |χ n x-1|≤1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hv n x).2)]
        linarith [(hv n x).1]
      calc
        |χ n x*f x-f x|=|χ n x-1| * |f x| := by rw [←abs_mul];congr 1;ring
        _≤1*|f x| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _≤ε := by simpa only [one_mul] using (lt_of_not_ge hfx).le

/-- Actual bounded-source representatives of cutoff approximants converge
in L-infinity, not merely pointwise. This uses genuine zero-boundary
uniform approximation and keeps the exact same original source. -/
theorem cutoff_sources_tendsto_top (D : Domain) (χ : ℕ→Plane→ℝ)
    (hχ : ∀n,Continuous (χ n)) (hval : ∀n x,0≤χ n x ∧ χ n x≤1)
    (f : Plane→ℝ) (hf : MemLp f ∞ (volume.restrict D.region))
    (hlim : ∀ε>0,∀ᶠn in atTop,∀x∈closure D.region,|χ n x*f x-f x|≤ε) :
    ∃F : ℕ→Lp ℝ ∞ (volume.restrict D.region),
      (∀n,F n=ᵐ[volume.restrict D.region] fun x=>χ n x*f x) ∧
      (∀n,‖F n‖≤‖hf.toLp f‖) ∧
      Tendsto F atTop (𝓝 (hf.toLp f)) := by
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr
      (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hmem (n : ℕ) : MemLp (fun x=>χ n x*f x) ∞ (volume.restrict D.region) := by
    apply hf.of_le ((hχ n).aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖χ n x*f x‖≤‖f x‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hval n x).1,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hval n x).2
  let F (n : ℕ) := (hmem n).toLp (fun x=>χ n x*f x)
  have he (n : ℕ) : F n=ᵐ[volume.restrict D.region] fun x=>χ n x*f x :=
    MemLp.coeFn_toLp (hmem n)
  refine ⟨F,he,?_,?_⟩
  · intro n
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he n,MemLp.coeFn_toLp hf] with x hx hy
    rw [hx,hy,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hval n x).1,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hval n x).2
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim (ε/2) (half_pos hε))
    refine ⟨N,fun n hn=>?_⟩
    rw [dist_eq_norm]
    have hb : ‖F n-hf.toLp f‖≤ε/2 := by
      have hh := Lp.norm_le_of_ae_bound (f:=F n-hf.toLp f) (half_pos hε).le ?_
      · simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul] using hh
      · filter_upwards [Lp.coeFn_sub (F n) (hf.toLp f),he n,MemLp.coeFn_toLp hf,
          ae_restrict_mem D.isOpen.measurableSet] with x hx hy hz hxΩ
        rw [hx]
        change ‖F n x-hf.toLp f x‖≤ε/2
        rw [hy,hz,Real.norm_eq_abs]
        exact hN n hn x (subset_closure hxΩ)
    exact hb.trans_lt (half_lt_self hε)

end PlanarPDE.RobinMinimum
