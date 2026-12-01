import LinearFiniteOrthogonalityLimit
import LinearEntireOrthogonality
import LinearLimitNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell

/-- The same physical limiting pair is a common dilation once its genuine
entire equation and the passed original testing orthogonality are available. -/
theorem physical_orthogonal_limit_is_dilation {κ : ℝ} (hκ : 0<κ)
    {U V : GramPlane → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (heU : ∀x,-Laplacian.laplacian U x=translationCoefficientU κ/translationCoefficientV κ*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖x‖)*V x)
    (heV : ∀x,-Laplacian.laplacian V x=translationCoefficientV κ/translationCoefficientU κ*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖x‖)*U x)
    {M : ℝ} (hb : ∀x,|U x|+|V x|≤M)
    (ho : ∀i:Fin 2,(∫x:GramPlane,entireTranslationTest i x*(U x+V x))=0) :
    ∃c:ℝ,∀x,
      U x=translationCoefficientU κ*c*(2+fderiv ℝ
        (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ*c*(2+fderiv ℝ
        (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ)).v ‖y‖) x x) := by
  have hcu : 0<translationCoefficientU κ := div_pos (Real.exp_pos _) hκ
  have hcv : 0<translationCoefficientV κ := Real.exp_pos _
  obtain ⟨hfu,hfv,heu,hev⟩ := physical_limit_normalization hκ hU hV heU heV
  have hnb := physical_limit_normalized_bound hκ hb
  have horth : ∀i:Fin 2,(∫x:GramPlane,entireTranslationTest i x*
      (translationCoefficientU κ*(U x/translationCoefficientU κ)+
       translationCoefficientV κ*(V x/translationCoefficientV κ)))=0 := by
    intro i
    have he (x:GramPlane) : translationCoefficientU κ*(U x/translationCoefficientU κ)+
        translationCoefficientV κ*(V x/translationCoefficientV κ)=U x+V x := by
      field_simp
    simp_rw [he]
    exact ho i
  obtain ⟨c,hc⟩ := actual_orthogonal_entire_kernel_is_dilation hκ hfu hfv heu hev
    ⟨_,fun x=>⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hnb x),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hnb x)⟩⟩ horth
  refine ⟨c,fun x=>⟨?_,?_⟩⟩
  · have hh := (div_eq_iff hcu.ne').mp (hc x).1
    rw [hh]
    ring
  · have hh := (div_eq_iff hcv.ne').mp (hc x).2
    rw [hh]
    ring

/-- The original finite-domain testing identities, literal manuscript scale,
and an already selected locally uniform physical limit leave only dilation.
This preserves exactly the same pair and the same subsequence. -/
theorem matching_blowup_orthogonality_is_dilation {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0<ρ)
    {p κ ell : ℕ → ℝ} {κ₀ E : ℝ} (hp : Tendsto p atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hκ₀ : 0<κ₀) (hell : ∀n,|ell n|≤E)
    (ξ : ℕ → GramPlane) (hi : ∀n,Metric.ball (ξ n) ρ⊆Ω)
    {u v : ℕ → GramPlane → ℝ}
    (hu : ∀n,ContinuousOn (u n) Ω) (hv : ∀n,ContinuousOn (v n) Ω)
    {M : ℝ} (hM : 0≤M) (hb : ∀n x,x∈Ω→|u n x|+|v n x|≤M)
    {U V : GramPlane → ℝ} (hUC2 : ContDiff ℝ 2 U) (hVC2 : ContDiff ℝ 2 V)
    (heU : ∀x,-Laplacian.laplacian U x=translationCoefficientU κ₀/translationCoefficientV κ₀*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖x‖)*V x)
    (heV : ∀x,-Laplacian.laplacian V x=translationCoefficientV κ₀/translationCoefficientU κ₀*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖x‖)*U x)
    (hbUV : ∀x,|U x|+|V x|≤M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hU : ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n)
      (ξ (φ n)+Real.exp (-(p (φ n)*concentrationRate (κ (φ n))+ell (φ n))) • y))
        U atTop (Metric.closedBall 0 R))
    (hV : ∀R:ℝ,TendstoUniformlyOn (fun n y=>v (φ n)
      (ξ (φ n)+Real.exp (-(p (φ n)*concentrationRate (κ (φ n))+ell (φ n))) • y))
        V atTop (Metric.closedBall 0 R))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1)
    {B : ℝ} (hB : ∀r,|χ r|≤B)
    (ho : ∀n (i:Fin 2),(∫x in Ω,ProjectedLinear.translationTestingWeight χ
      (Real.exp (-(p n*concentrationRate (κ n)+ell n))) (ξ n) i x*(u n x+v n x))=0) :
    ∃c:ℝ,∀x,
      U x=translationCoefficientU κ₀*c*(2+fderiv ℝ
        (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ₀*c*(2+fderiv ℝ
        (fun y:GramPlane=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x) := by
  have hδ := matching_scale_tendsto hp hκ hκ₀ hell
  have hχ0 : χ 0=1 := (show χ =ᶠ[𝓝 (0:ℝ)] (fun _=>1) from hnear).eq_of_nhds
  have ho' := original_orthogonality_subsequence_limit hΩ hρ
    (fun n=>Real.exp_pos (-(p n*concentrationRate (κ n)+ell n))) hδ ξ hi
    hu hv hM hb hφ hU hV hχ hχ0 hB ho
  exact physical_orthogonal_limit_is_dilation hκ₀ hUC2 hVC2 heU heV hbUV ho'

end RadialPower.LinearInverse
