import PaperGreenCompact
import PaperQuotient
import LeastEnergyLpNorming
import LeastEnergyCompactNormAttainment
import LeastEnergyNormalizedMinimizer
import LeastEnergyLpAbsolute
import LeastEnergyMinimizerVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy PlanarPDE.GreenQuotient
open scoped ENNReal Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
local notation "r" => ENNReal.ofReal ((p+1)/p)
local notation "s" => ENNReal.ofReal (q+1)
local notation "t" => ENNReal.ofReal (p+1)
local notation "u" => ENNReal.ofReal ((q+1)/q)

private theorem conjugates {a : ℝ} (ha : 2≤a) : (a+1).HolderConjugate ((a+1)/a) := by
  apply Real.holderConjugate_iff.mpr
  have ha' : 0<a := by linarith
  have haa : 0<a+1 := by linarith
  exact ⟨by linarith,by field_simp; ring⟩

/-- The adjoint pairing is obtained by integrating the continuously varying Green rows
as vectors in the dual source space. This construction works on the original C² domain. -/
theorem quotient_attained [Fact (1 ≤ r)] [Fact (1 ≤ s)] :
    ∃f : Lp ℝ r μ, ‖operator D hg hp hq f‖ = 1 ∧
      ‖f‖ = quotient D hg p q hp hq ∧ 0 < quotient D hg p q hp hq := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let : Fact (1 ≤ t) := ⟨quotient_target_exponent hp⟩
  let : Fact (1 ≤ u) := ⟨quotient_source_exponent hq⟩
  let : ENNReal.HolderConjugate r t := (conjugates hp).symm.ennrealOfReal
  let : ENNReal.HolderConjugate s u := (conjugates hq).ennrealOfReal
  let : ENNReal.HolderConjugate u s := (conjugates hq).symm.ennrealOfReal
  let T := operator D hg hp hq
  have hi : Function.Injective T := operator_injective D hg hp hq
  have hT0 : T ≠ 0 := by
    intro hz
    obtain ⟨c,hc⟩ := D.nonempty
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp D.isOpen c hc
    let f := normalizedBallSource c ε
    have hf : MemLp f r μ := (normalizedBallSource_memLp_top c ε D.region).mono_exponent le_top
    have hnorm : 0 < ‖hf.toLp f‖ := by
      rw [Lp.norm_toLp,normalizedBallSource_realLpNorm hε
        (zero_lt_one.trans_le (original_young_exponents hp hq).1) hsub]
      positivity
    exact (norm_pos_iff.mp hnorm) (hi (by simp only [hz,zero_apply]))
  let J := row D hg (p+1) (by linarith)
  have hJ : Continuous J := row_continuous D hg _ _
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn hJ.continuousOn
  have hmem : MemLp J s μ := MemLp.of_bound hJ.aestronglyMeasurable M
    ((ae_restrict_mem D.isOpen.measurableSet).mono (fun x hx=>hM x (subset_closure hx)))
  let W := hmem.toLp J
  let S := ContinuousLinearMap.lsmul ℝ ℝ (E := Lp ℝ t μ)
  let A := (S.lpPairing μ u s).flip W
  let B := realLpPairing μ s u
  let C := realLpPairing μ r t
  have hadj (f : Lp ℝ r μ) (g : Lp ℝ u μ) : B (T f) g = C f (A g) := by
    change realLpPairing μ s u (T f) g = C f (S.lpPairing μ u s g W)
    rw [realLpPairing_apply,S.lpPairing_eq_integral,←(C f).integral_comp_comm
      (memLp_one_iff_integrable.mp (S.memLp_of_bilin 1 (Lp.memLp g) (Lp.memLp W)))]
    apply integral_congr_ae
    filter_upwards [operator_ae D hg hp hq f,hmem.coeFn_toLp] with x hx hw
    change (T f x) * g x = C f (g x • W x)
    rw [map_smul,smul_eq_mul,hw,hx,mul_comm]
    congr 1
    change potential D hg f x = realLpPairing μ r t f (J x)
    rw [realLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [((uniform_rows D hg (p+1) (by linarith)).memLp x).coeFn_toLp] with y hy
    exact (mul_comm _ _).trans (congrArg (fun b=> f y*b) hy.symm)
  obtain ⟨x,hxn,hTx⟩ := compact_norm_attainment_of_norming_pairings T A B C
    (compact_operator D hg hp hq) hT0 (realLpPairing_bound _ _ _) (realLpPairing_bound _ _ _)
    (by
      intro y hy
      obtain ⟨g,hgn,hgi⟩ := exists_lp_norming_function μ (conjugates hq) y hy
      exact ⟨g,hgn,by simpa only [B,realLpPairing_apply] using hgi⟩)
    (by
      intro h hh
      obtain ⟨f,hfn,hfi⟩ := exists_lp_norming_function μ (conjugates hp) h hh
      exact ⟨f,hfn,by simpa only [C,realLpPairing_apply,mul_comm] using hfi⟩) hadj
  exact normalized_quotient_minimizer_of_norm_attainment T hi hT0 hxn hTx

theorem nonnegative_minimizer [Fact (1 ≤ r)] [Fact (1 ≤ s)] :
    let T := operator D hg hp hq
    let S := quotient D hg p q hp hq
    ∃f : Lp ℝ r μ, ‖T f‖ = 1 ∧ ‖f‖ = S ∧ 0 < S ∧
      (∀ᵐ x ∂μ, 0 ≤ f x) ∧ (∀ᵐ x ∂μ, 0 ≤ T f x) ∧
      ∀ h : Lp ℝ r μ, (∫ x, f x^(1/p)*h x ∂μ) =
        S^((p+1)/p)*(∫ x, (T f x)^q*T h x ∂μ) := by
  let T := operator D hg hp hq
  let S := quotient D hg p q hp hq
  obtain ⟨f,hTf,hf,hS⟩ := quotient_attained D hg hp hq
  have habs : ∀ᵐ x ∂μ, |T f x| ≤ T (lpAbs f) x := by
    filter_upwards [operator_ae D hg hp hq f,operator_ae D hg hp hq (lpAbs f),
      ae_restrict_mem D.isOpen.measurableSet] with x hx hx' hΩ
    change |operator D hg hp hq f x| ≤ operator D hg hp hq (lpAbs f) x
    rw [hx,hx']
    apply abs_integral_le_integral_abs.trans_eq
    apply integral_congr_ae
    filter_upwards [lpAbs_coeFn f,ae_restrict_mem D.isOpen.measurableSet] with y hy hyΩ
    rw [abs_mul,abs_of_nonneg (kernel_bounds D hg hΩ hyΩ).1]
    exact congrArg (K D hg (x,y)*·) hy.symm
  have hge : 1 ≤ ‖T (lpAbs f)‖ := by
    apply hTf.symm.le.trans
    apply Lp.norm_le_norm_of_ae_le
    exact habs.mono (fun x hx=>hx.trans (le_abs_self _))
  have hfn : ‖lpAbs f‖ = S := (lpAbs_norm f).trans hf
  have hle := normQuotientInf_mul_image_le T (operator_injective D hg hp hq) (lpAbs f)
  change S * ‖T (lpAbs f)‖ ≤ ‖lpAbs f‖ at hle
  rw [hfn] at hle
  have hTn : ‖T (lpAbs f)‖ = 1 := le_antisymm (by nlinarith only [hle,hS]) hge
  have hpos := habs.mono (fun x hx=>(abs_nonneg _).trans hx)
  refine ⟨lpAbs f,hTn,hfn,hS,lpAbs_nonneg f,hpos,?_⟩
  intro h
  have hp0 : 0 < p := by linarith
  have he : (p+1)/p-1 = 1/p := by field_simp; ring
  have hv := normalized_minimizer_integral_euler μ (conjugates hp).symm.lt (conjugates hq).lt
    T (operator_injective D hg hp hq) (lpAbs f) hS hfn hTn (lpAbs_nonneg f) hpos h
  simpa only [he,add_sub_cancel_right,quotient,T] using hv

end PlanarArxiv.GreenOperator
