import LinearFiniteOrthogonalityRescaling
import LinearWeightedBlowupLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- Genuine original-domain orthogonality passes to the same expanding-domain
limit. The bound is only on the original domain, and the literal indicator,
Jacobian, cutoff, and integrable testing weight are all retained. -/
theorem original_orthogonality_passes_to_blowup {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0<ρ)
    {δ : ℕ → ℝ} (hδ : ∀n,0<δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (ξ : ℕ → GramPlane) (hi : ∀n,Metric.ball (ξ n) ρ⊆Ω)
    {u v : ℕ → GramPlane → ℝ}
    (hu : ∀n,ContinuousOn (u n) Ω) (hv : ∀n,ContinuousOn (v n) Ω)
    {M : ℝ} (hM : 0≤M) (hb : ∀n x,x∈Ω→|u n x|+|v n x|≤M)
    {U V : GramPlane → ℝ}
    (hU : ∀y,Tendsto (fun n=>u n (ξ n+δ n • y)) atTop (𝓝 (U y)))
    (hV : ∀y,Tendsto (fun n=>v n (ξ n+δ n • y)) atTop (𝓝 (V y)))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0=1)
    {B : ℝ} (hB : ∀r,|χ r|≤B)
    (ho : ∀n (i:Fin 2),(∫x in Ω,
      ProjectedLinear.translationTestingWeight χ (δ n) (ξ n) i x*(u n x+v n x))=0) :
    ∀i:Fin 2,(∫y:GramPlane,entireTranslationTest i y*(U y+V y))=0 := by
  intro i
  have hl := weighted_blowup_integral_tendsto hΩ hρ hδ hδ0 ξ hi
    (u:=fun n x=>u n x+v n x) (fun n=>(hu n).add (hv n)) hM
    (fun n x hx=>(abs_add_le _ _).trans (hb n x hx))
    (fun y=>(hU y).add (hV y)) hχ hχ0 hB (entireTranslationTest_integrable i)
  have he (n:ℕ) : (∫y:GramPlane,χ (δ n*‖y‖)*entireTranslationTest i y*
      Ω.indicator (fun x=>u n x+v n x) (ξ n+δ n • y))=0 := by
    rw [← original_translation_test_rescaling hΩ.measurableSet (hδ n)]
    exact ho n i
  simp_rw [he] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

/-- A subsequence already selected for genuine local uniform convergence
keeps the original orthogonality. No replacement limit is chosen. -/
theorem original_orthogonality_subsequence_limit {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0<ρ)
    {δ : ℕ → ℝ} (hδ : ∀n,0<δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (ξ : ℕ → GramPlane) (hi : ∀n,Metric.ball (ξ n) ρ⊆Ω)
    {u v : ℕ → GramPlane → ℝ}
    (hu : ∀n,ContinuousOn (u n) Ω) (hv : ∀n,ContinuousOn (v n) Ω)
    {M : ℝ} (hM : 0≤M) (hb : ∀n x,x∈Ω→|u n x|+|v n x|≤M)
    {U V : GramPlane → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hU : ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n)+δ (φ n) • y))
      U atTop (Metric.closedBall 0 R))
    (hV : ∀R:ℝ,TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n)+δ (φ n) • y))
      V atTop (Metric.closedBall 0 R))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0=1)
    {B : ℝ} (hB : ∀r,|χ r|≤B)
    (ho : ∀n (i:Fin 2),(∫x in Ω,
      ProjectedLinear.translationTestingWeight χ (δ n) (ξ n) i x*(u n x+v n x))=0) :
    ∀i:Fin 2,(∫y:GramPlane,entireTranslationTest i y*(U y+V y))=0 := by
  apply original_orthogonality_passes_to_blowup hΩ hρ (fun n=>hδ (φ n))
    (hδ0.comp hφ.tendsto_atTop) (fun n=>ξ (φ n)) (fun n=>hi (φ n))
    (fun n=>hu (φ n)) (fun n=>hv (φ n)) hM (fun n=>hb (φ n))
    (χ:=χ) (B:=B)
  · intro y
    exact (hU ‖y‖).tendsto_at (by simp)
  · intro y
    exact (hV ‖y‖).tendsto_at (by simp)
  · exact hχ
  · exact hχ0
  · exact hB
  · exact fun n=>ho (φ n)

end RadialPower.LinearInverse
