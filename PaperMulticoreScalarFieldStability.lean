import PaperNormalizedGreenC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
local notation "Plane" => PlanarPDE.Plane

theorem compact_scalar_moving_target_limit {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set X} (hSc : IsCompact S)
    (F : ℕ→X→V) (G : X→V) (s c : ℕ→ℝ) {s₀ c₀ γ : ℝ}
    (hF : ∀n,ContinuousOn (F n) S) (hG : ContinuousOn G S)
    (hs : Tendsto s atTop (𝓝 s₀)) (hc : Tendsto c atTop (𝓝 c₀)) (he : s₀*γ=c₀)
    (hFG : TendstoUniformlyOn F (fun x=>γ • G x) atTop S) :
    TendstoUniformlyOn (fun n x=>s n • F n x-c n • G x) (fun _=>0) atTop S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let Fc (n:ℕ) : C(S,V) := ⟨fun x=>F n x,(hF n).domRestrict⟩
  let Gc : C(S,V) := ⟨fun x=>G x,hG.domRestrict⟩
  have hFc : Tendsto Fc atTop (𝓝 (γ • Gc)) :=
    ((continuousOn_const.smul hG).tendsto_domRestrict_iff_tendstoUniformlyOn hF).mpr hFG
  have hh := (hs.smul hFc).sub (hc.smul (tendsto_const_nhds (x:=Gc)))
  simp only [smul_smul,he,sub_self] at hh
  exact (continuousOn_const.tendsto_domRestrict_iff_tendstoUniformlyOn
    (fun n=>(continuousOn_const.smul (hF n)).sub (continuousOn_const.smul hG))).mp hh

/-- Uniform actual values and closed-domain within derivatives are
stable under a scalar normalization and a moving scalar target. -/
theorem compact_scalar_moving_target_C1 {C S : Set Plane}
    (hUD : UniqueDiffOn ℝ C) (hSc : IsCompact S) (hS : S⊆C)
    (f : ℕ→Plane→ℝ) (G : Plane→ℝ) (s c : ℕ→ℝ) {s₀ c₀ γ : ℝ}
    (hf : ∀n,ContDiffOn ℝ 1 (f n) C) (hG : ContDiffOn ℝ 1 G C)
    (hs : Tendsto s atTop (𝓝 s₀)) (hc : Tendsto c atTop (𝓝 c₀)) (he : s₀*γ=c₀)
    (hv : ∀ε>0,∀ᶠn in atTop,∀x∈S,|f n x-γ*G x|<ε)
    (hd : ∀ε>0,∀ᶠn in atTop,∀x∈S,
      ‖fderivWithin ℝ (fun y=>f n y-γ*G y) C x‖<ε) :
    ∀ε>0,∀ᶠn in atTop,∀x∈S,|s n*f n x-c n*G x|<ε ∧
      ‖fderivWithin ℝ (fun y=>s n*f n y-c n*G y) C x‖<ε := by
  have hfv : TendstoUniformlyOn f (fun x=>γ • G x) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hv ε hε] with n hn x hx
    simpa only [smul_eq_mul,Real.dist_eq,abs_sub_comm] using hn x hx
  have hvalue := compact_scalar_moving_target_limit hSc f G s c
    (fun n=>(hf n).continuousOn.mono hS) (hG.continuousOn.mono hS) hs hc he hfv
  let Df n := fderivWithin ℝ (f n) C
  let DG := fderivWithin ℝ G C
  have hDf n : ContinuousOn (Df n) S :=
    ((hf n).continuousOn_fderivWithin hUD (by norm_num)).mono hS
  have hDG : ContinuousOn DG S :=
    (hG.continuousOn_fderivWithin hUD (by norm_num)).mono hS
  have hid n x (hx:x∈C) :
      fderivWithin ℝ (fun y=>f n y-γ*G y) C x=Df n x-γ • DG x := by
    change fderivWithin ℝ ((f n)-(fun y=>γ*G y)) C x=_
    rw [fderivWithin_sub (hUD x hx) ((hf n).differentiableOn one_ne_zero x hx)
      ((hG.differentiableOn one_ne_zero x hx).const_mul γ),
      fderivWithin_const_mul (hUD x hx) (hG.differentiableOn one_ne_zero x hx)]
  have hfd : TendstoUniformlyOn Df (fun x=>γ • DG x) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hd ε hε] with n hn x hx
    have hh := hn x hx
    rw [hid n x (hS hx)] at hh
    simpa only [dist_eq_norm,norm_sub_rev] using hh
  have hderivative := compact_scalar_moving_target_limit hSc Df DG s c hDf hDG hs hc he hfd
  have hnew n x (hx:x∈C) :
      fderivWithin ℝ (fun y=>s n*f n y-c n*G y) C x=s n • Df n x-c n • DG x := by
    change fderivWithin ℝ ((fun y=>s n*f n y)-(fun y=>c n*G y)) C x=_
    rw [fderivWithin_sub (hUD x hx) (((hf n).differentiableOn one_ne_zero x hx).const_mul _)
      ((hG.differentiableOn one_ne_zero x hx).const_mul _),
      fderivWithin_const_mul (hUD x hx) ((hf n).differentiableOn one_ne_zero x hx),
      fderivWithin_const_mul (hUD x hx) (hG.differentiableOn one_ne_zero x hx)]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvalue ε hε,
    Metric.tendstoUniformlyOn_iff.mp hderivative ε hε] with n hn hm x hx
  constructor
  · simpa only [dist_zero_left,Real.norm_eq_abs,smul_eq_mul] using hn x hx
  · rw [hnew n x (hS hx)]
    simpa only [dist_zero_left] using hm x hx

end PlanarArxiv.Multicore
