import PaperConcentrationThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
theorem atom_mem_support (μ : Measure X) (x : X) (hx : 0<μ {x}) :
    x∈μ.support := by
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  exact hx.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- The two cross-threshold exclusions imply one finite common support.
The two atomic weight functions are kept distinct. -/
theorem common_atomic_support [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) {t : ℝ} (ht : 0<t)
    (hμ : ∀x, (ν : Measure X) {x}<ENNReal.ofReal t → x∉(μ : Measure X).support)
    (hν : ∀x, (μ : Measure X) {x}<ENNReal.ofReal t → x∉(ν : Measure X).support) :
    ∃ F : Finset X, F.Nonempty ∧
      (μ : Measure X).support=(F : Set X) ∧ (ν : Measure X).support=(F : Set X) ∧
      (∀x∈F, t≤(μ : Measure X).real {x} ∧ t≤(ν : Measure X).real {x}) ∧
      (μ : Measure X)=∑x∈F,(μ : Measure X) {x} • Measure.dirac x ∧
      (ν : Measure X)=∑x∈F,(ν : Measure X) {x} • Measure.dirac x ∧
      (∑x∈F,(μ : Measure X).real {x})=1 ∧
      (∑x∈F,(ν : Measure X).real {x})=1 ∧ (F.card : ℝ)*t≤1 := by
  classical
  have hpos : 0<ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  have hμbound (x : X) (hx : x∈(μ : Measure X).support) : ENNReal.ofReal t≤(ν : Measure X) {x} :=
    le_of_not_gt (fun h=>hμ x h hx)
  have hνbound (x : X) (hx : x∈(ν : Measure X).support) : ENNReal.ofReal t≤(μ : Measure X) {x} :=
    le_of_not_gt (fun h=>hν x h hx)
  have hsame : (μ : Measure X).support=(ν : Measure X).support := by
    apply Subset.antisymm
    · intro x hx; exact atom_mem_support _ x (hpos.trans_le (hμbound x hx))
    · intro x hx; exact atom_mem_support _ x (hpos.trans_le (hνbound x hx))
  have hheavy : (μ : Measure X).support={x : X | ENNReal.ofReal t≤(μ : Measure X) {x}} := by
    ext x
    constructor
    · intro hx; exact hνbound x (hsame ▸ hx)
    · intro hx; exact atom_mem_support _ x (hpos.trans_le hx)
  have hsum : (∑'x : X,(μ : Measure X) {x})≤1 := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    simpa only [sum_measure_singleton] using (prob_le_one (μ:=(μ : Measure X)) (s:=(F : Set X)))
  have hfinite := ENNReal.finite_const_le_of_tsum_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hsum) hpos.ne'
  let F := hfinite.toFinset
  have hFs : (μ : Measure X).support=(F : Set X) := hheavy.trans (by simp [F])
  have hFt : (ν : Measure X).support=(F : Set X) := hsame.symm.trans hFs
  have hμae : ∀ᵐ x ∂(μ : Measure X),x∈F := by
    have h := (μ : Measure X).support_mem_ae
    change ∀ᵐ x ∂(μ : Measure X),x∈(μ : Measure X).support at h
    rwa [hFs] at h
  have hνae : ∀ᵐ x ∂(ν : Measure X),x∈F := by
    have h := (ν : Measure X).support_mem_ae
    change ∀ᵐ x ∂(ν : Measure X),x∈(ν : Measure X).support at h
    rwa [hFt] at h
  have hμdecomp := Measure.ae_mem_finset_iff.mp hμae
  have hνdecomp := Measure.ae_mem_finset_iff.mp hνae
  have hFnonempty : F.Nonempty := by
    by_contra h
    have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : (μ : Measure X)=0 := by simpa [he] using hμdecomp
    have := congrArg (fun m : Measure X=>m univ) hz
    simp at this
  have hweights (x : X) (hx : x∈F) :
      t≤(μ : Measure X).real {x} ∧ t≤(ν : Measure X).real {x} := by
    have hxμ : x∈(μ : Measure X).support := by rwa [hFs]
    have hxν : x∈(ν : Measure X).support := by rwa [hFt]
    constructor
    · simpa only [measureReal_def,ENNReal.toReal_ofReal ht.le] using
        ENNReal.toReal_mono (measure_ne_top _ _) (hνbound x hxν)
    · simpa only [measureReal_def,ENNReal.toReal_ofReal ht.le] using
        ENNReal.toReal_mono (measure_ne_top _ _) (hμbound x hxμ)
  have sumReal (m : ProbabilityMeasure X) (hm : ∀ᵐ x ∂(m : Measure X),x∈F) :
      (∑x∈F,(m : Measure X).real {x})=1 := by
    have hfull : (m : Measure X) (F : Set X)=1 := by
      have he := measure_congr (show (F : Set X)=ᵐ[(m : Measure X)] univ by
        filter_upwards [hm] with x hx
        apply propext
        change (x∈F) ↔ True
        exact iff_true_intro hx)
      simpa only [measure_univ] using he
    have h := congrArg ENNReal.toReal (show (∑x∈F,(m : Measure X) {x})=1 by
      simpa only [sum_measure_singleton] using hfull)
    simpa only [ENNReal.toReal_sum (fun x _=>measure_ne_top _ _),ENNReal.toReal_one,
      measureReal_def] using h
  have hsumμ := sumReal μ hμae
  refine ⟨F,hFnonempty,hFs,hFt,hweights,hμdecomp,hνdecomp,hsumμ,sumReal ν hνae,?_⟩
  calc
    (F.card : ℝ)*t=∑_x∈F,t := by simp
    _ ≤ ∑x∈F,(μ : Measure X).real {x} := Finset.sum_le_sum (fun x hx=>(hweights x hx).1)
    _ = 1 := hsumμ

end PlanarArxiv.Concentration
