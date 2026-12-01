import PaperGreenSections
import PaperGreenLp
import LeastEnergyLpPairing
import LinearClosedDatumLpOperator
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear PlanarPDE.LeastEnergy
open scoped ENNReal Topology BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p : ℝ} (hp : 2≤p)
local notation "r" => ENNReal.ofReal ((p+1)/p)
local notation "t" => ENNReal.ofReal (p+1)

include hp in
private theorem conjugate_exponents : ((p+1)/p).HolderConjugate (p+1) := by
  apply Real.HolderConjugate.symm
  apply Real.holderConjugate_iff.mpr
  have hp' : 0<p := by linarith
  have hpp : 0<p+1 := by linarith
  exact ⟨by linarith,by field_simp; ring⟩

include hp in
private theorem pairing_eq [Fact (1 ≤ r)] [Fact (1 ≤ t)] [ENNReal.HolderConjugate r t]
    (f : Lp ℝ r μ) (x : P) :
    realLpPairing μ r t f (row D hg (p+1) (by linarith) x) = potential D hg f x := by
  rw [realLpPairing_apply]
  apply integral_congr_ae
  have he := ((uniform_rows D hg (p+1) (by linarith)).memLp x).coeFn_toLp
  filter_upwards [he] with y hy
  exact (congrArg (fun b=> f y*b) hy).trans (mul_comm _ _)

include hp in
theorem continuous_zero_boundary [Fact (1 ≤ r)] (f : Lp ℝ r μ) :
    Continuous (potential D hg f) ∧ EqOn (potential D hg f) (fun _=>0) (frontier D.region) := by
  let : Fact (1 ≤ t) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let : ENNReal.HolderConjugate r t := (conjugate_exponents hp).ennrealOfReal
  constructor
  · exact ((realLpPairing μ r t f).continuous.comp (row_continuous D hg (p+1) (by linarith))).congr
      (fun x=>pairing_eq D hg hp f x)
  · intro x hx
    have ho : x∉D.region := by simpa only [D.isOpen.interior_eq] using hx.2
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro y
    have hn : (x,y)∉offDiagonal D := fun h=>ho h.1
    simp only [K,indicator_of_notMem hn,zero_mul,Pi.zero_apply]

theorem compact_operator {q : ℝ} (hq : 2≤q) [Fact (1 ≤ r)] [Fact (1≤ENNReal.ofReal (q+1))] :
    IsCompactOperator (operator D hg hp hq) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let : Fact (1 ≤ t) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let : ENNReal.HolderConjugate r t := (conjugate_exponents hp).ennrealOfReal
  let J := row D hg (p+1) (by linarith)
  have hc : Continuous J := row_continuous D hg _ _
  let Q := realLpPairing μ r t
  let A : Set (closure D.region →ᵇ ℝ) :=
    {g | ∃ f : Lp ℝ r μ, ‖f‖≤1 ∧ ∀x : closure D.region,g x=Q f (J x)}
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn hc.continuousOn
  have hi (f : Lp ℝ r μ) (hf : ‖f‖≤1) (v : Lp ℝ t μ) : |Q f v|≤‖v‖ :=
    (realLpPairing_bound μ r t f v).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (one_mul _))
  have hA : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A
    · rintro g x ⟨f,hf,he⟩
      rw [he x]
      exact abs_le.mp ((hi f hf _).trans (hM x x.property))
    · intro x
      apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      have hnear := (hc.comp continuous_subtype_val).continuousAt (x:=x) (ball_mem_nhds _ hε)
      filter_upwards [hnear] with y hy
      intro g
      obtain ⟨f,hf,he⟩ := g.property
      rw [he x,he y,dist_eq_norm,←map_sub]
      have hyd : dist (J y) (J x)<ε := mem_ball.mp hy
      rw [dist_comm,dist_eq_norm] at hyd
      exact (hi f hf _).trans_lt hyd
  let L := closedDatumLpOperator D.isOpen (ENNReal.ofReal (q+1))
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (operator D hg hp hq).toLinearMap (show 0<(1:ℝ) by norm_num)).mpr
  apply (hA.image L.continuous).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hA.image L.continuous).isClosed
  rintro v ⟨f,hf,rfl⟩
  have hfn : ‖f‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hf
  let g : closure D.region →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x=>potential D hg f x,(continuous_zero_boundary D hg hp f).1.comp continuous_subtype_val⟩
  have hgA : g∈A := ⟨f,hfn,fun x=>(pairing_eq D hg hp f x).symm⟩
  refine ⟨g,subset_closure hgA,?_⟩
  apply Lp.ext
  apply EventuallyEq.trans _ (operator_ae D hg hp hq f).symm
  filter_upwards [closedDatumLpOperator_coeFn D.isOpen (ENNReal.ofReal (q+1)) g,
    ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
  exact hx.trans (closedDatumExtension_apply g x (subset_closure hΩ))

end PlanarArxiv.GreenOperator
