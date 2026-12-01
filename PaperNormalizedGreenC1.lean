import PaperGreenPairClosedC1
import Mathlib.Topology.UniformSpace.CompactConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- Uniform convergence on a compact is stable under a scalar denominator
converging to a nonzero limit. The proof works in any real normed space. -/
theorem compact_inverse_scalar_limit {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set X} (hSc : IsCompact S)
    (F : ℕ → X → V) (G : X → V) (b : ℕ → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hF : ∀ n, ContinuousOn (F n) S) (hG : ContinuousOn G S)
    (hb : Tendsto b atTop (𝓝 γ))
    (hFG : TendstoUniformlyOn F (fun x => γ • G x) atTop S) :
    TendstoUniformlyOn (fun n x => (b n)⁻¹ • F n x) G atTop S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let Fc (n : ℕ) : C(S,V) := ⟨fun x => F n x,(hF n).domRestrict⟩
  let Gc : C(S,V) := ⟨fun x => G x,hG.domRestrict⟩
  have hFc : Tendsto Fc atTop (𝓝 (γ • Gc)) :=
    ((continuousOn_const.smul hG).tendsto_domRestrict_iff_tendstoUniformlyOn hF).mpr hFG
  have hh := (hb.inv₀ hγ).smul hFc
  simp only [smul_smul,inv_mul_cancel₀ hγ,one_smul] at hh
  exact (hG.tendsto_domRestrict_iff_tendstoUniformlyOn
    (fun n => continuousOn_const.smul (hF n))).mp hh

/-- If s*f tends uniformly to γ*G and the true scaled mass s*t tends to γ,
division by the own mass t gives uniform convergence to G. -/
theorem compact_own_mass_field_limit {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set X} (hSc : IsCompact S)
    (f : ℕ → X → V) (G : X → V) (s t : ℕ → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hs : ∀ n, s n ≠ 0) (hf : ∀ n, ContinuousOn (f n) S) (hG : ContinuousOn G S)
    (hm : Tendsto (fun n => s n*t n) atTop (𝓝 γ))
    (hv : TendstoUniformlyOn (fun n x => s n • f n x) (fun x => γ • G x) atTop S) :
    TendstoUniformlyOn (fun n x => (t n)⁻¹ • f n x) G atTop S := by
  have h := compact_inverse_scalar_limit hSc (fun n x => s n • f n x) G
    (fun n => s n*t n) hγ (fun n => continuousOn_const.smul (hf n)) hG hm hv
  have he (n : ℕ) (x : X) : (s n*t n)⁻¹ • (s n • f n x)=(t n)⁻¹ • f n x := by
    rw [mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (hs n),mul_one]
  simpa only [he] using h

/-- Stability of the actual closed-domain within derivative under own-mass
normalization. Value and derivative errors remain uniform on every compact,
including compact sets lying on the boundary. -/
theorem compact_own_mass_closed_C1_limit {C S : Set E}
    (hUD : UniqueDiffOn ℝ C) (hSc : IsCompact S) (hS : S ⊆ C)
    (f : ℕ → E → ℝ) (G : E → ℝ) (s t : ℕ → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hs : ∀ n, s n ≠ 0)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) C) (hG : ContDiffOn ℝ 1 G C)
    (hm : Tendsto (fun n => s n*t n) atTop (𝓝 γ))
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, |s n*f n x-γ*G x| < ε)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderivWithin ℝ (fun y => s n*f n y-γ*G y) C x‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |f n x/t n-G x| < ε ∧
      ‖fderivWithin ℝ (fun y => f n y/t n-G y) C x‖ < ε := by
  have hfv : TendstoUniformlyOn (fun n x => s n • f n x) (fun x => γ • G x) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hv ε hε] with n hn x hx
    simpa only [smul_eq_mul,Real.dist_eq,abs_sub_comm] using hn x hx
  have hvalue := compact_own_mass_field_limit hSc f G s t hγ hs
    (fun n => (hf n).continuousOn.mono hS) (hG.continuousOn.mono hS) hm hfv
  let Df (n : ℕ) := fderivWithin ℝ (f n) C
  let DG := fderivWithin ℝ G C
  have hfD (n : ℕ) : ContinuousOn (Df n) S :=
    ((hf n).continuousOn_fderivWithin hUD (by norm_num)).mono hS
  have hGD : ContinuousOn DG S :=
    (hG.continuousOn_fderivWithin hUD (by norm_num)).mono hS
  have hderiv (n : ℕ) (x : E) (hx : x ∈ C) :
      fderivWithin ℝ (fun y => s n*f n y-γ*G y) C x=s n • Df n x-γ • DG x := by
    change fderivWithin ℝ ((fun y => s n*f n y)-(fun y => γ*G y)) C x= _
    rw [fderivWithin_sub (hUD x hx)
      (((hf n).differentiableOn one_ne_zero x hx).const_mul (s n))
      ((hG.differentiableOn one_ne_zero x hx).const_mul γ),
      fderivWithin_const_mul (hUD x hx) ((hf n).differentiableOn one_ne_zero x hx),
      fderivWithin_const_mul (hUD x hx) (hG.differentiableOn one_ne_zero x hx)]
  have hvD : TendstoUniformlyOn (fun n x => s n • Df n x) (fun x => γ • DG x) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hd ε hε] with n hn x hx
    have hh := hn x hx
    rw [hderiv n x (hS hx)] at hh
    simpa only [dist_eq_norm,norm_sub_rev] using hh
  have hderivative := compact_own_mass_field_limit hSc Df DG s t hγ hs hfD hGD hm hvD
  have hnormalized (n : ℕ) (x : E) (hx : x ∈ C) :
      fderivWithin ℝ (fun y => f n y/t n-G y) C x=(t n)⁻¹ • Df n x-DG x := by
    have he : (fun y => f n y/t n)=(fun y => (t n)⁻¹*f n y) := by ext y; simp [div_eq_mul_inv,mul_comm]
    change fderivWithin ℝ ((fun y => f n y/t n)-G) C x= _
    rw [he,fderivWithin_sub (hUD x hx)
      (((hf n).differentiableOn one_ne_zero x hx).const_mul ((t n)⁻¹))
      (hG.differentiableOn one_ne_zero x hx),
      fderivWithin_const_mul (hUD x hx) ((hf n).differentiableOn one_ne_zero x hx)]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvalue ε hε,
    Metric.tendstoUniformlyOn_iff.mp hderivative ε hε] with n hn hm x hx
  constructor
  · simpa only [smul_eq_mul,Real.dist_eq,abs_sub_comm,div_eq_mul_inv,mul_comm] using hn x hx
  · rw [hnormalized n x (hS hx)]
    simpa only [dist_eq_norm,norm_sub_rev] using hm x hx

end PlanarArxiv.Concentration
