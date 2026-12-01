import PaperMorseProjectedCoreMass
import PaperMorseSharpPotentialMass
import PaperResidualExteriorActualPower
import ConstructionFiniteEnergyPartition

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The full physical weighted mass is the sum of the actual core limits.
The moving exterior vanishes by the original projected power estimate. -/
theorem actual_projected_weighted_mass {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u κ₀:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 κ₀)) (hκ₀:0<κ₀)
    (side:Bool) (w:ℕ→E→ℝ) (W:Fin N→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω))
    (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (hw:∀i R,TendstoUniformlyOn
      (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y)) (W i) atTop (closedBall 0 R)) :
    let q:=fun n=>if side then (d n).potentialU else (d n).potentialV
    let Q:=if side then
      (fun y:E=>translationCoefficientU κ₀/translationCoefficientV κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖))
      else (fun y:E=>translationCoefficientV κ₀/translationCoefficientU κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖))
    Tendsto (fun n=>∫x in Ω,q n x*w n x) atTop (𝓝 (∑i,∫y:E,Q y*W i y)) := by
  intro q Q
  have hin3:∀ξ∈K,∀i,ball (ξ i) (3*ρ)⊆Ω:=fun ξ hξ i=>
    (ball_subset_ball (by linarith : 3*ρ≤4*ρ)).trans (hinside ξ hξ i)
  have hqc(n:ℕ):ContinuousOn (q n) (closure Ω):=by
    cases side
    · exact (d n).potentials_continuous.2
    · exact (d n).potentials_continuous.1
  have hqi(n:ℕ):IntegrableOn (fun x=>q n x*w n x) Ω:=
    (((hqc n).mul (hwc n)).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hcore(i:Fin N):Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),q n x*w n x)
      atTop (𝓝 (∫y:E,Q y*W i y)):=by
    exact (actual_projected_core_mass ho hb hg hJ hk₀ hk hm hρ hH hCg hCr hin3
      d hp hκ hκ₀ i side w (W i) hM
      (fun n=>((hwc n).mono ((hin3 (d n).ξ (d n).hξ i).trans subset_closure)).aestronglyMeasurable measurableSet_ball)
      (fun n x hx=>hwb n x (subset_closure (hin3 (d n).ξ (d n).hξ i hx))) (hw i)).2.2
  obtain ⟨P,_hP,hpow⟩:=uniform_actual_exterior_powers_potentials (M:=0)
    ho hb hg hholder hα hα1 hJ hk₀ hk hm hρ hH (by norm_num) hK hinside
  have hsmall:∀ᶠn in atTop,∀x∈Ω\⋃i,ball ((d n).ξ i) (3*ρ),
      |q n x*w n x|≤M*Real.exp (-(d n).p):=by
    filter_upwards [hp.eventually_ge_atTop P] with n hn x hx
    have hfar:∀i,ρ≤‖x-(d n).ξ i‖:=by
      intro i
      have hh:¬x∈ball ((d n).ξ i) (3*ρ):=fun hi=>hx.2 (mem_iUnion.mpr ⟨i,hi⟩)
      simp only [mem_ball,dist_eq_norm,not_lt] at hh
      linarith
    have hh:=(hpow (d n).p (d n).κ hn (d n).hκ).2.2
      (d n).hp (d n).hq (d n).ξ (d n).hξ (d n).z (d n).RU (d n).RV
      (d n).hz (d n).hspec x (subset_closure hx.1) hfar
    have hq:|q n x|≤Real.exp (-(d n).p):=by
      have hpw:=hh.2.2.2
      simp only [Real.rpow_zero,one_mul] at hpw
      change (d n).potentialU x+(d n).potentialV x≤Real.exp (-(d n).p) at hpw
      have hnon:=(d n).potentials_nonnegative (subset_closure hx.1)
      cases side
      · change |(d n).potentialV x|≤_
        rw [abs_of_nonneg hnon.2]
        linarith only [hpw,hnon.1]
      · change |(d n).potentialU x|≤_
        rw [abs_of_nonneg hnon.1]
        linarith only [hpw,hnon.2]
    rw [abs_mul]
    exact (mul_le_mul hq (hwb n x (subset_closure hx.1)) (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hlim:Tendsto (fun n=>M*Real.exp (-(d n).p)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).const_mul M
  exact finite_moving_core_integral_tendsto ho.measurableSet hb.measure_lt_top
    (fun n i=>ball ((d n).ξ i) (3*ρ)) (fun _ _=>measurableSet_ball)
    (fun n i=>hin3 (d n).ξ (d n).hξ i) (fun n=>hdisj (d n).ξ (d n).hξ)
    (Eventually.of_forall hqi) (fun n=>mul_nonneg hM (Real.exp_pos _).le) hlim hsmall hcore

end PlanarArxiv.Construction
