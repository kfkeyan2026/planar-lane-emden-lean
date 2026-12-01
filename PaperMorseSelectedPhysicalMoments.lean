import PaperMorseSelectedTangentProfile
import PaperMorseTangentWeightedMoment
import PaperMorseScalarBarrierIdentity
import PaperMorseSameWitnessPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology NNReal ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy RadialPower RadialPower.ReducedEquations
open RadialPower.Matching RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

theorem physical_weighted_tangent_limit {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁)
    (p:ℕ→ℝ)(hp:∀n,F.P≤p n)(hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (e T:ℕ→E→ℝ) (ν:Fin N×Fin 2) (v:Fin N→E)
    (hec:∀n,ContinuousOn (e n) (closure D.region)) (hTc:∀n,ContinuousOn (T n) (closure D.region))
    (heb:∀n x,x∈closure D.region→|e n x|≤1) {C:ℝ} (hC:0≤C)
    (hbT:∀n x,x∈closure D.region→|p n*F.radius (p n) (hp n) κ ν.1*T n x|≤C)
    (hel:∀j R,TendstoUniformlyOn (fun n y=>e n ((F.Ξ (p n) (hp n) κ).val j+F.radius (p n) (hp n) κ j • y))
      (translationMode (v j)) atTop (closedBall 0 R))
    (hTl:∀j R,TendstoUniformlyOn (fun n y=>p n*F.radius (p n) (hp n) κ ν.1*
      T n ((F.Ξ (p n) (hp n) κ).val j+F.radius (p n) (hp n) κ j • y))
      (fun y=>if j=ν.1 then (-2*Real.exp (1/2))*translationMode (EuclideanSpace.single ν.2 1) y else 0)
      atTop (closedBall 0 R)):
    Tendsto (fun n=>p n*F.radius (p n) (hp n) κ ν.1*(∫x in D.region,
      (p n*((F.scalarSolution (p n) (hp n) κ hκ).u x)^(p n-1))*e n x*T n x)) atTop
      (𝓝 ((-2*Real.exp (1/2))*translationGramMass*v ν.1 ν.2)):=by
  obtain ⟨_,hρ,hH,hCg,hM,_,_⟩:=F.constants
  obtain ⟨hm,hσ,_,hη,_,_⟩:=F.parameters
  let t:=fun n=>(κ,F.Ξ (p n) (hp n) κ)
  let d:=fun n=>(F.B (p n) (hp n)).d (t n)
  let z:=fun n=>(F.B (p n) (hp n)).z (t n)
  have hdp n:(d n).p=p n:=(F.B (p n) (hp n)).hdp _
  have hdk n:(d n).κ=(κ:ℝ):=(F.B (p n) (hp n)).hdk _
  have hdx n:(d n).ξ=(F.Ξ (p n) (hp n) κ).val:=(F.B (p n) (hp n)).hdx _
  have hδ n i:(d n).cellScale i=F.radius (p n) (hp n) κ i:=by
    simp only [ActualLinearBackground.cellScale,hdp,hdk,radius,d,t]
  have hdt:Tendsto (fun n=>(d n).p) atTop atTop:=by simpa only [hdp] using hpt
  have hkt:Tendsto (fun n=>(d n).κ) atTop (𝓝 1):=by simp only [hdk,hκ];exact tendsto_const_nhds
  have ht:=scaled_tangent_weighted_moment D.isOpen _ hg hholder hα hα₁ F.interval hk₀ hk hσ hm.le hρ hH
    hCg.le hCg.le hη hM (isCompact_closedBall a F.R) F.inside
    (fun x hx i j hij=>(F.separate x hx i j hij).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith)))
    d hdt hkt z (fun n=>(F.B (p n) (hp n)).small (t n)) e T ν.1 ν.2 v hec hTc heb hC
    (by simpa only [hdp,hδ] using hbT)
    (by simpa only [hdx,hδ] using hel)
    (by simpa only [hdp,hdx,hδ] using hTl)
  simp only [hdp,hδ] at ht
  apply ht.congr'
  filter_upwards with n
  congr 1
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro x hx
  have hf:=F.scalar_fields (p n) (hp n) κ hκ
  exact congrArg (fun b:ℝ=>b*e n x*T n x) (sharp_potentials_of_scalar_solution D _ hg (d n) (z n) ((hdk n).trans hκ) (hdp n)
    (F.scalarSolution (p n) (hp n) κ hκ) hf.2.1 hf.2.2 x hx).2

theorem physical_test_limit (hd:∀p hp,(F.B p hp).d=(F.A p hp).d)
    (p:ℕ→ℝ)(hp:∀n,F.P≤p n)(hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (e:ℕ→E→ℝ) (v:Fin N→E)
    (hec:∀n,ContinuousOn (e n) (closure D.region))
    (heb:∀n x,x∈closure D.region→|e n x|≤1)
    (hel:∀j R,TendstoUniformlyOn (fun n y=>e n ((F.Ξ (p n) (hp n) κ).val j+F.radius (p n) (hp n) κ j • y))
      (translationMode (v j)) atTop (closedBall 0 R)) (ν:Fin N×Fin 2):
    Tendsto (fun n=>∫x in D.region,((F.A (p n) (hp n)).d (κ,F.Ξ (p n) (hp n) κ)).testingWeight F.χ ν x*e n x)
      atTop (𝓝 (translationTestCoefficient*v ν.1 ν.2)):=by
  let ξ:=fun n=>(F.Ξ (p n) (hp n) κ).val ν.1
  have hρ:=F.constants.2.1
  have ht:=physical_translation_test_limit D.isOpen hρ (fun n=>Real.exp_pos _)
    (F.radius_tendsto hp hpt κ hκ ν.1) ξ
    (fun n=>(ball_subset_ball (by linarith : F.ρ≤4*F.ρ)).trans (F.inside _ (F.Ξ (p n) (hp n) κ).property ν.1))
    e (fun n=>(hec n).mono subset_closure) zero_le_one (fun n x hx=>heb n x (subset_closure hx))
    (v ν.1) (fun y=>(hel ν.1 ‖y‖).tendsto_at (by simp))
    F.cutoffSmooth.continuous (F.cutoffOne _ le_rfl hρ.le)
    (fun s=>by rw [abs_of_nonneg (F.cutoffRange s).1];exact (F.cutoffRange s).2) ν.2
  simpa only [ActualLinearBackground.testingWeight,ActualC1ReducedFamily.hdp,ActualC1ReducedFamily.hdk,
    ActualC1ReducedFamily.hdx,ξ,radius,hd] using ht

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
