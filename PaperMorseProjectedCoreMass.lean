import PaperMorseCoreMass
import PaperProjectedPotentialConvergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectedLinear
open RadialPower.ProjectionCell RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The complete physical core mass is derived from the same actual matching
background. Both its limiting coefficient and its tail domination are supplied
by the construction, rather than assumed as spectral inputs. -/
theorem actual_projected_core_mass {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u κ₀:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (3*ρ)⊆Ω)
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 κ₀)) (hκ₀:0<κ₀)
    (i:Fin N) (side:Bool) (w:ℕ→E→ℝ) (W:E→ℝ) {M:ℝ} (hM:0≤M)
    (hwm:∀n,AEStronglyMeasurable (w n) (volume.restrict (ball ((d n).ξ i) (3*ρ))))
    (hwb:∀n,∀x∈ball ((d n).ξ i) (3*ρ),|w n x|≤M)
    (hw:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y)) W atTop (closedBall 0 R)) :
    let q:=fun n=>if side then (d n).potentialU else (d n).potentialV
    let Q:=if side then
      (fun y:E=>translationCoefficientU κ₀/translationCoefficientV κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖))
      else (fun y:E=>translationCoefficientV κ₀/translationCoefficientU κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖))
    (∀ᶠn in atTop,IntegrableOn (fun x=>q n x*w n x) (ball ((d n).ξ i) (3*ρ))) ∧
    Integrable (fun y=>Q y*W y) ∧
    Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),q n x*w n x) atTop
      (𝓝 (∫y:E,Q y*W y)) := by
  intro q Q
  have hqc(n:ℕ):ContinuousOn (q n) (ball ((d n).ξ i) (3*ρ)):=by
    have hh:=(d n).potentials_continuous
    cases side
    · exact hh.2.mono ((hinside (d n).ξ (d n).hξ i).trans subset_closure)
    · exact hh.1.mono ((hinside (d n).ξ (d n).hξ i).trans subset_closure)
  obtain ⟨P,C,_hP,hC,hmajor⟩:=ActualLinearBackground.inner_potentials_uniform_majorant
    hJ hk₀ hk hm hρ hH hCg hCr hinside
  have hqb:∀ᶠn in atTop,∀y∈ball (0:E) (3*ρ/(d n).cellScale i),
      |(d n).cellScale i^2*q n ((d n).ξ i+(d n).cellScale i • y)|≤C*(1+‖y‖)^(-m):=by
    filter_upwards [hp.eventually_ge_atTop P] with n hn y hy
    have hh:=hmajor (d n) hn i y hy
    cases side
    · exact hh.2
    · exact hh.1
  have hq:∀y,Tendsto (fun n=>(d n).cellScale i^2*q n ((d n).ξ i+(d n).cellScale i • y))
      atTop (𝓝 (Q y)):=by
    intro y
    have ht:=actual_projected_potentials_tendsto_locally_uniform ho hb hg hJ hk₀ hk hm
      (by positivity : 0<3*ρ) hH hCg hCr (fun n=>(d n).p) (fun n=>(d n).κ)
      hp hκ (fun n=>(d n).hκ) hκ₀ (fun n=>(d n).hp) (fun n=>(d n).hq)
      (fun n=>(d n).ξ) (fun n=>(d n).z) (fun n=>(d n).RU) (fun n=>(d n).RV)
      (fun n=>(d n).hz) (fun n=>(d n).hspec) (fun n=>(d n).hmatch)
      i (fun n=>hinside (d n).ξ (d n).hξ i) (fun n=>(d n).herr i)
      (fun n=>(d n).hrem i) (‖y‖+1)
    have hy:y∈closedBall (0:E) (‖y‖+1):=by
      simp only [mem_closedBall,dist_zero_right]
      linarith
    cases side
    · exact ht.2.tendsto_at hy
    · exact ht.1.tendsto_at hy
  have hwp(y:E):Tendsto (fun n=>w n ((d n).ξ i+(d n).cellScale i • y)) atTop (𝓝 (W y)):=
    (hw (‖y‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  exact GroundStateEnergy.physical_core_mass_convergence hm (by positivity) hC.le hM
    (fun n=>(d n).cellScale_pos i) (ActualLinearBackground.cellScale_tendsto hk₀ d hp i)
    (fun n=>(d n).ξ i) q w Q W hqc hwm hqb hwb hq hwp

end PlanarArxiv.Construction
