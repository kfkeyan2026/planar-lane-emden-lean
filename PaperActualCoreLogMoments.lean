import LinearCorePhysicalMoment
import PaperProjectedPotentialConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Both literal projected-potential logarithmic moments converge to their
actual amplitude-normalized entire limits. Their decay and local coefficient
convergence are derived from the same actual matching and projection data. -/
theorem actual_projected_log_moments_converge {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr κ₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop) (hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκI:∀n,κ n∈Icc k₀ k₁) (hκ₀:0<κ₀)
    (hp1:∀n,1<p n) (hq1:∀n,1<κ n*p n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ)
    (hz:∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H)
    (hspec:∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
      (ξ n) (z n) (RU n) (RV n))
    (hmatch:∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0)
    (i:Fin N) (hinside:∀n,ball (ξ n i) ρ⊆Ω)
    (herr:∀n x,x∈ball (ξ n i) ρ→
      |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
      |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖)
    (hrem:∀n x,x∈ball (ξ n i) ρ→
      |localRemainderU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n) i x|+
      |localRemainderV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n) i x|≤
        Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n)

    (w:ℕ→E→ℝ) (W:E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (ball (ξ n i) ρ))
    (hwb:∀n x,x∈ball (ξ n i) ρ→|w n x|≤M)
    (hw:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>w n (ξ n i+Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))•y))
      W atTop (closedBall 0 R)) :
    let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
    let AU:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n)
    let AV:=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n)
    let QA:=fun y:E=>translationCoefficientU κ₀/translationCoefficientV κ₀*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖)
    let QB:=fun y:E=>translationCoefficientV κ₀/translationCoefficientU κ₀*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖)
    (∀ᶠn in atTop,IntegrableOn (fun x=>Real.log (‖x-ξ n i‖/δ n)*AU n x*w n x) (ball (ξ n i) ρ) ∧
      IntegrableOn (fun x=>Real.log (‖x-ξ n i‖/δ n)*AV n x*w n x) (ball (ξ n i) ρ)) ∧
    Integrable (fun y=>Real.log ‖y‖*QA y*W y) ∧
    Integrable (fun y=>Real.log ‖y‖*QB y*W y) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) ρ,Real.log (‖x-ξ n i‖/δ n)*AU n x*w n x) atTop
      (𝓝 (∫y:E,Real.log ‖y‖*QA y*W y)) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) ρ,Real.log (‖x-ξ n i‖/δ n)*AV n x*w n x) atTop
      (𝓝 (∫y:E,Real.log ‖y‖*QB y*W y)) := by
  dsimp only
  let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  let AU:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n)
  let AV:=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n)
  let QA:=fun y:E=>translationCoefficientU κ₀/translationCoefficientV κ₀*
    Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖)
  let QB:=fun y:E=>translationCoefficientV κ₀/translationCoefficientU κ₀*
    Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖)
  have hd (n:ℕ):0<δ n := Real.exp_pos _
  have hδ:Tendsto δ atTop (𝓝 0) := matching_scale_tendsto hp hκ hκ₀ (fun n=>(hz n i).1)
  obtain ⟨P,C,_hP,hC,hpot⟩:=uniform_actual_local_potential (n:=N) hΩ hb hgraph hJ hk₀ hk hm
    hρ.le hH hCg hCr
  have hc (n:ℕ):ContinuousOn (AU n) (ball (ξ n i) ρ) ∧
      ContinuousOn (AV n) (ball (ξ n i) ρ) := by
    have hCU:ContinuousOn (fun x=>∑j,matchedProjectionU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
        (ξ n) (z n) (RU n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.1.continuousOn)
    have hCV:ContinuousOn (fun x=>∑j,matchedProjectionV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
        (ξ n) (z n) (RV n) j x) (closure Ω) :=
      continuousOn_finsetSum _ (fun j _=>(hspec n j).2.2.2.1.continuousOn)
    exact ⟨((hCV.rpow_const (fun _ _=>Or.inr (by linarith [hp1 n]))).const_mul _).mono
      ((hinside n).trans subset_closure),
      ((hCU.rpow_const (fun _ _=>Or.inr (by linarith [hq1 n]))).const_mul _).mono
      ((hinside n).trans subset_closure)⟩
  have hbounds:∀ᶠn in atTop,∀y∈ball (0:E) (ρ/δ n),
      |δ n^2*AU n (ξ n i+δ n•y)|≤C*(1+‖y‖)^(-m) ∧
      |δ n^2*AV n (ξ n i+δ n•y)|≤C*(1+‖y‖)^(-m) := by
    filter_upwards [hp.eventually (eventually_ge_atTop P)] with n hn y hy
    have hx:ξ n i+δ n•y∈ball (ξ n i) ρ := (affine_core_mem_iff (hd n) (ξ n i) y ρ).mpr hy
    have hxΩ:=hinside n hx
    have hdistr:‖ξ n i+δ n•y-ξ n i‖=δ n*‖y‖ := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)]
    have hnN:=actual_projected_sums_nonnegative hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
      (ξ n) (z n) (RU n) (RV n) (hspec n) _ (subset_closure hxΩ)
    have hA:0≤δ n^2*AU n (ξ n i+δ n•y) := mul_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith [hp1 n]) (Real.rpow_nonneg hnN.2.1 _))
    have hB:0≤δ n^2*AV n (ξ n i+δ n•y) := mul_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith [hq1 n]) (Real.rpow_nonneg hnN.1 _))
    have hraw:=((hpot (p n) (κ n) hn (hκI n)).2.2 (hp1 n) (hq1 n) (ξ n) (z n)
      (hz n) (RU n) (RV n) (hspec n) (hmatch n) i _ hxΩ hx (herr n _ hx) (hrem n _ hx)).2
    have hbnd:δ n^2*(AU n (ξ n i+δ n•y)+AV n (ξ n i+δ n•y))≤C*(1+‖y‖)^(-m) := by
      simpa only [δ,AU,AV,projectedPotentialU,projectedPotentialV,hdistr,
        ←mul_assoc,inv_mul_cancel₀ (hd n).ne',one_mul] using hraw
    rw [abs_of_nonneg hA,abs_of_nonneg hB]
    constructor <;> nlinarith only [hbnd,hA,hB]
  have hconv:=actual_projected_potentials_tendsto_locally_uniform hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
    p κ hp hκ hκI hκ₀ hp1 hq1 ξ z RU RV hz hspec hmatch i hinside herr hrem
  have hqa (y:E):Tendsto (fun n=>δ n^2*AU n (ξ n i+δ n•y)) atTop (𝓝 (QA y)) := by
    exact (hconv (‖y‖+1)).1.tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  have hqb (y:E):Tendsto (fun n=>δ n^2*AV n (ξ n i+δ n•y)) atTop (𝓝 (QB y)) := by
    exact (hconv (‖y‖+1)).2.tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  have hwp (y:E):Tendsto (fun n=>w n (ξ n i+δ n•y)) atTop (𝓝 (W y)) :=
    (hw (‖y‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  obtain ⟨hIa,hLA,hTA⟩:=physical_core_log_moment_convergence hm hρ hC.le hM hd hδ (fun n=>ξ n i)
    AU w QA W (fun n=>(hc n).1) hwc
    (hbounds.mono (fun n hn y hy=>(hn y hy).1)) hwb hqa hwp
  obtain ⟨hIb,hLB,hTB⟩:=physical_core_log_moment_convergence hm hρ hC.le hM hd hδ (fun n=>ξ n i)
    AV w QB W (fun n=>(hc n).2) hwc
    (hbounds.mono (fun n hn y hy=>(hn y hy).2)) hwb hqb hwp
  exact ⟨hIa.and hIb,hLA,hLB,hTA,hTB⟩

end PlanarArxiv.Construction
