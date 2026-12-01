import PaperGreenCompact
import PaperClassicalEnergy
import NormalizedBoundaryLocalPoisson
import Mathlib.Analysis.Normed.Lp.SmoothApprox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set MeasureTheory Metric Filter InnerProductSpace PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear PlanarPDE.LeastEnergy DifferentialGeometry.Analysis
open scoped Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region

private def PositiveSmooth {a : ENNReal} (f : Lp ℝ a μ) :=
  ∃ g : P → ℝ, f =ᵐ[μ] g ∧ ContDiff ℝ 1 g ∧ ∀ x∈D.region, 0 < g x

private theorem ext_positive {a : ENNReal} [Fact (1 ≤ a)] (ha : a ≠ ⊤)
    (L M : Lp ℝ a μ →L[ℝ] ℝ)
    (h : ∀ f, PositiveSmooth D f → L f = M f) (f : Lp ℝ a μ) : L f = M f := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  apply closure_minimal _ (isClosed_eq L.continuous M.continuous)
    (Lp.dense_hasCompactSupport_contDiff («μ» := volume.restrict D.region) ha f)
  rintro k ⟨g,hgk,_,hgc⟩
  obtain ⟨b,hb⟩ := D.compact.exists_bound_of_continuousOn hgc.continuous.continuousOn
  let c := |b|+1
  have hc : 0 < c := by dsimp [c]; positivity
  let m := (memLp_const (p:=a) c : MemLp (fun _ : P=>c) a μ).toLp (fun _=>c)
  have hem := (memLp_const (p:=a) c : MemLp (fun _ : P=>c) a μ).coeFn_toLp
  have hm := h m ⟨_,hem,contDiff_const,fun _ _=>hc⟩
  have hkm : PositiveSmooth D (k+m) := by
    refine ⟨fun x=>g x+c,?_,(hgc.of_le (by norm_num)).add contDiff_const,?_⟩
    · filter_upwards [Lp.coeFn_add k m,hgk,hem] with x hx hy hz
      exact hx.trans (congrArg₂ (·+·) hy hz)
    · intro x hx
      have hb' := hb x (subset_closure hx)
      dsimp only [c]
      rw [Real.norm_eq_abs] at hb'
      linarith only [(abs_le.mp hb').1,le_abs_self b]
  have he := h (k+m) hkm
  change L k = M k
  simpa only [map_add,hm,add_left_inj] using he

variable {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
local notation "r" => ENNReal.ofReal ((p+1)/p)
local notation "s" => ENNReal.ofReal (q+1)
local notation "t" => ENNReal.ofReal (p+1)
local notation "u" => ENNReal.ofReal ((q+1)/q)

include hp in
theorem potential_classical [Fact (1 ≤ r)] (f : Lp ℝ r μ) {a : P→ℝ}
    (he : f =ᵐ[μ] a) (ha : ContDiffOn ℝ 1 a D.region) :
    ContDiffOn ℝ 2 (potential D hg f) D.region ∧
      ∀ x∈D.region, -Laplacian.laplacian (potential D hg f) x=a x := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  apply local_continuous_distribution_C1_classical D.isOpen (continuous_zero_boundary D hg hp f).1 ha
  intro φ hφ hc hs
  have hd := distribution D hg (Lp.stronglyMeasurable f).measurable
    ((Lp.memLp f).integrable (Fact.out : 1 ≤ r)) (hφ.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) hc hs
  simp_rw [mul_neg,integral_neg] at hd
  have hf : (∫ y in D.region,φ y*f y) = ∫ y in D.region,a y*φ y := by
    apply integral_congr_ae
    exact he.mono (fun y hy=>(congrArg (φ y*·) hy).trans (mul_comm _ _))
  linarith only [hd,hf]

include hp in
private theorem positive_solution_data [Fact (1 ≤ r)] (f : Lp ℝ r μ) {a : P→ℝ}
    (he : f =ᵐ[μ] a) (ha : ContDiff ℝ 1 a) (hpos : ∀ x∈D.region,0<a x) :
    let U := potential D hg f
    (∀ x∈D.region,0 < U x) ∧ MemLp (DeGiorgi.smoothGradField U) 2 μ := by
  let U := potential D hg f
  obtain ⟨hUr,hEq⟩ := potential_classical D hg hp f he ha.contDiffOn
  obtain ⟨hUc,hUz⟩ := continuous_zero_boundary D hg hp f
  have hnon (x : P) (hx : x∈D.region) : 0≤U x := by
    apply integral_nonneg_of_ae
    filter_upwards [he,ae_restrict_mem D.isOpen.measurableSet] with y hy hyΩ
    exact mul_nonneg (kernel_bounds D hg hx hyΩ).1 (hy ▸ (hpos y hyΩ).le)
  have hstrict (x : P) (hx : x∈D.region) : 0<U x := by
    apply lt_of_le_of_ne (hnon x hx)
    intro hz
    have hmin : IsLocalMin U x := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      exact hz ▸ hnon y hy
    have hΔ := laplacian_nonneg_of_localMin ((hUr x hx).contDiffAt (D.isOpen.mem_nhds hx)) hmin
    linarith only [hΔ,hEq x hx,hpos x hx]
  exact ⟨hstrict,LevelTest.grad_L2 D hUr hUc.continuousOn hUz hstrict ha.continuous.continuousOn
    (fun x hx=>(hpos x hx).le) hEq⟩

/-- Dirichlet reciprocity on the full conjugate source spaces of the original domain. -/
theorem reciprocity [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ u)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s u] [ENNReal.HolderConjugate r t]
    (f : Lp ℝ r μ) (g : Lp ℝ u μ) :
    realLpPairing μ s u (operator D hg hp hq f) g =
    realLpPairing μ r t f (operator D hg hq hp g) := by
  let T := operator D hg hp hq
  let A := operator D hg hq hp
  let B := realLpPairing μ s u
  let C := realLpPairing μ r t
  apply ext_positive D ENNReal.ofReal_ne_top ((B.flip g).comp T) (C.flip (A g)) _ f
  intro k hk
  apply ext_positive D ENNReal.ofReal_ne_top (B (T k)) ((C k).comp A) _ g
  rintro l ⟨b,heb,hb,hbpos⟩
  obtain ⟨a,hea,ha,hapos⟩ := hk
  let U := potential D hg k
  let V := potential D hg l
  obtain ⟨hu,hueq⟩ := potential_classical D hg hp k hea ha.contDiffOn
  obtain ⟨hv,hveq⟩ := potential_classical D hg hq l heb hb.contDiffOn
  obtain ⟨hup,hug⟩ := positive_solution_data D hg hp k hea ha hapos
  obtain ⟨hvp,hvg⟩ := positive_solution_data D hg hq l heb hb hbpos
  obtain ⟨huc,huz⟩ := continuous_zero_boundary D hg hp k
  obtain ⟨hvc,hvz⟩ := continuous_zero_boundary D hg hq l
  have h1 := (LevelTest.cross_identity D hu hv hvc.continuousOn hvz hvp
    ha.continuous.continuousOn (fun x hx=>(hapos x hx).le) hueq hug hvg).2
  have h2 := (LevelTest.cross_identity D hv hu huc.continuousOn huz hup
    hb.continuous.continuousOn (fun x hx=>(hbpos x hx).le) hveq hvg hug).2
  change realLpPairing μ s u (T k) l = realLpPairing μ r t k (A l)
  rw [realLpPairing_apply,realLpPairing_apply]
  calc
    _ = ∫ x in D.region,b x*U x := by
      apply integral_congr_ae
      filter_upwards [heb,operator_ae D hg hp hq k] with x h₁ h₂
      exact (congrArg₂ (·*·) h₂ h₁).trans (mul_comm _ _)
    _ = ∫ x in D.region,a x*V x := h2.symm.trans (by
      rw [←h1]; apply integral_congr_ae; exact .of_forall (fun _=>real_inner_comm _ _))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hea,operator_ae D hg hq hp l] with x h₁ h₂
      exact congrArg₂ (·*·) h₁.symm h₂.symm

end PlanarArxiv.GreenOperator
