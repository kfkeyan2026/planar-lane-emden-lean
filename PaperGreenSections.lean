import PaperGreenOperator
import Mathlib.MeasureTheory.Function.UniformIntegrable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear PDELibNextR25.PlanarGreenRobin
open scoped ENNReal NNReal Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region

theorem continuousAt_section {y x : P} (hy : y∈D.region) (hne : x≠y) :
    ContinuousAt (fun z=>K D hg (z,y)) x := by
  classical
  let A := Perron.domain D hg
  let S := ({y} : Set P)ᶜ
  have hm : J.symm y∈A.region := by
    change J (J.symm y)∈D.region
    rwa [J.apply_symm_apply]
  have hc (z : P) (hz : z∈closure D.region) : J.symm z∈closure A.region := by
    change J.symm z∈closure (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_closure]
    change J (J.symm z)∈closure D.region
    rwa [J.apply_symm_apply]
  have hcont : ContinuousOn (fun z=>Perron.green D hg z y) (S ∩ closure D.region) := by
    have h1 : ContinuousOn (fun z : P=>fundamental (J.symm y) (J.symm z)) (S ∩ closure D.region) := by
      apply ContinuousOn.div_const
      apply ContinuousOn.neg
      apply ContinuousOn.log (J.symm.continuous.sub continuous_const).norm.continuousOn
      intro z hz
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h=>hz.1 (J.symm.injective h)))
    exact h1.sub ((regularPart_harmonic hm).2.comp J.symm.continuous.continuousOn (fun z hz=>hc z hz.2))
  have he z (hz : z∈S ∩ frontier D.region) : Perron.green D hg z y=0 := by
    apply kernel_boundary hm
    change J.symm z∈frontier (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_frontier]
    change J (J.symm z)∈frontier D.region
    simpa only [J.apply_symm_apply] using hz.2
  have hpiece : ContinuousOn (D.region.piecewise (fun z=>Perron.green D hg z y) (fun _=>0)) S :=
    ContinuousOn.piecewise he hcont continuousOn_const
  have hsection : ContinuousOn (fun z=>K D hg (z,y)) S := by
    apply hpiece.congr
    intro z hz
    by_cases h : z∈D.region
    · have hw : (z,y)∈offDiagonal D := ⟨h,hy,hz⟩
      simp only [K,indicator_of_mem hw,piecewise_eq_of_mem _ _ _ h]
    · have hw : (z,y)∉offDiagonal D := fun hh=>h hh.1
      simp only [K,indicator_of_notMem hw,piecewise_eq_of_notMem _ _ _ h]
  exact hsection.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hne)

private theorem tail_le (C : ℝ≥0) (f g : P→ℝ) (x : P) (h : ‖f x‖ ≤ ‖g x‖) :
    ‖{z | C≤‖f z‖₊}.indicator f x‖ ≤ ‖{z | C≤‖g z‖₊}.indicator g x‖ := by
  by_cases hf : x∈{z | C≤‖f z‖₊}
  · have hg : x∈{z | C≤‖g z‖₊} := (show C≤‖f x‖₊ from hf).trans h
    simpa only [indicator_of_mem hf,indicator_of_mem hg] using h
  · rw [indicator_of_notMem hf,norm_zero]
    exact norm_nonneg _

private theorem row_le_translate (x y : P) :
    ‖K D hg (x,y)‖ ≤ ‖GreenQuotient.logKernel (radius D) (x-y)‖ := by
  by_cases hx : x∈D.region
  · by_cases hy : y∈D.region
    · obtain ⟨h0,hu⟩ := kernel_bounds D hg hx hy
      have hb := mem_ball_zero_iff.mpr (dist_lt_radius D (subset_closure hx) (subset_closure hy))
      rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (GreenQuotient.logKernel_nonneg (radius_pos D) _),
        GreenQuotient.logKernel,indicator_of_mem hb]
      exact hu
    · have hn : (x,y)∉offDiagonal D := fun h=>hy h.2.1
      simp only [K,indicator_of_notMem hn,norm_zero,norm_nonneg]
  · have hn : (x,y)∉offDiagonal D := fun h=>hx h.1
    simp only [K,indicator_of_notMem hn,norm_zero,norm_nonneg]

theorem uniform_rows (t : ℝ) (ht : 1≤t) :
    UniformIntegrable (fun x y : P=>K D hg (x,y)) (ENNReal.ofReal t) μ := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let k := GreenQuotient.logKernel (radius D)
  have hk := GreenQuotient.logKernel_memLp (radius_pos D) (zero_lt_one.trans_le ht)
  have hkm : Measurable k := GreenQuotient.logKernel_measurable (radius D)
  apply uniformIntegrable_of (ENNReal.one_le_ofReal.mpr ht) ENNReal.ofReal_ne_top
    (fun x=>((measurable_K D hg).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  intro ε hε
  obtain ⟨m,hm,hmass⟩ := hk.eLpNorm_indicator_norm_ge_pos_le hkm.stronglyMeasurable hε
  let M : ℝ≥0 := ⟨m,hm.le⟩
  let g := {z : P| M≤‖k z‖₊}.indicator k
  have hg' : Measurable g := hkm.indicator (measurableSet_le measurable_const hkm.nnnorm)
  have htail : eLpNorm g (ENNReal.ofReal t) volume ≤ ENNReal.ofReal ε := hmass
  refine ⟨M,fun x=>?_⟩
  let τ := fun y : P=>x-y
  have hpres : MeasurePreserving τ volume volume := (volume : Measure P).measurePreserving_sub_left x
  have ht1 : eLpNorm (g ∘ τ) (ENNReal.ofReal t) volume = eLpNorm g (ENNReal.ofReal t) volume :=
    eLpNorm_comp_measurePreserving hg'.aestronglyMeasurable hpres
  have he : (g ∘ τ) = {z:P | M≤‖(k ∘ τ) z‖₊}.indicator (k ∘ τ) := by
    funext z
    by_cases hz : M≤‖k (τ z)‖₊ <;> simp [g,Set.indicator,hz]
  calc
    _ ≤ eLpNorm (g ∘ τ) (ENNReal.ofReal t) μ := by
      rw [he]
      exact eLpNorm_mono (fun y=>tail_le M (fun z=>K D hg (x,z)) (k ∘ τ) y (row_le_translate D hg x y))
    _ ≤ eLpNorm (g ∘ τ) (ENNReal.ofReal t) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := ht1.le.trans htail

def row (t : ℝ) (ht : 1≤t) (x : P) : Lp ℝ (ENNReal.ofReal t) μ :=
  ((uniform_rows D hg t ht).memLp x).toLp (fun y=>K D hg (x,y))

theorem row_continuous (t : ℝ) (ht : 1≤t) [Fact (1≤ENNReal.ofReal t)] :
    Continuous (row D hg t ht) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hU := uniform_rows D hg t ht
  apply continuous_iff_seqContinuous.mpr
  intro xs x hxs
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n y=>K D hg (xs n,y)) (fun n=>hU.memLp (xs n))
    (fun y=>K D hg (x,y)) (hU.memLp x)).mpr
  apply tendsto_Lp_finite_of_tendsto_ae (ENNReal.one_le_ofReal.mpr ht) ENNReal.ofReal_ne_top
    (fun n=>(hU.memLp (xs n)).aestronglyMeasurable) (hU.memLp x)
  · intro ε hε
    obtain ⟨δ,hd,hbound⟩ := hU.unifIntegrable hε
    exact ⟨δ,hd,fun n=>hbound (xs n)⟩
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet, (volume.restrict D.region).ae_ne x] with y hy hne
    exact (continuousAt_section D hg hy hne.symm).tendsto.comp hxs

end PlanarArxiv.GreenOperator
