import PaperMorseConcentratedAmplitudeGram
import PaperMorseSelectedTangentFamily
import PaperMorseSelectedOuter
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open GroundStateEnergy Construction RadialPower RadialPower.Matching RadialPower.ReducedEquations
open RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,NormalizedBoundary.C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

theorem scalar_amplitude_gram (p:ℕ→ℝ) (hp:∀n,F.P≤p n) (hp₂:∀n,2≤p n)
    (hpt:Tendsto p atTop atTop) (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1):
    let Z:=fun n=>F.scalarSolution (p n) (hp n) κ hκ
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    ∃M:ℝ,0<M ∧ ∃θ:Fin N→E→ᵇℝ,∃g:ℕ→Fin N→Energy D.isOpen,
      (∀n i,(j (g n i):E→ℝ)=ᵐ[volume.restrict D.region](fun x=>θ i x*(Z n).u x)) ∧
      ∀i k,Tendsto (fun n=>inner ℝ (groundStateSchur D (Z n) (hp₂ n) (hp₂ n) (g n i)) (g n k))
        atTop (𝓝 (if i=k then -M else 0)):=by
  intro Z j
  have ha:a∈admissibleConfigurations N D.region:=F.admissible (mem_closedBall_self F.constants.1.le)
  let M:=2*Real.pi*Real.exp 1*radialB 1
  have hM:0<M:=by
    dsimp only [M]
    rw [(canonical_masses_closed_form zero_lt_one).2]
    positivity
  have hmeasure:∀φ:E→ᵇℝ,Tendsto (fun n=>p n*(∫x in D.region,φ x*((Z n).u x)^(p n+1)))
      atTop (𝓝 (M*(∑i,φ (a i)))):=by
    intro φ
    have hk:Tendsto (fun _ : ℕ=>(κ:ℝ)) atTop (𝓝 (1:ℝ)):=by
      simpa only [hκ] using (tendsto_const_nhds:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
    have hh:=(F.energy_limit.energy_measures p hp hpt (fun _=>κ) 1 hk zero_lt_one φ).2
    simp only [hκ,one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n=>by
      dsimp only
      congr 1
      apply setIntegral_congr_fun D.isOpen.measurableSet
      intro x hx
      dsimp only [Z]
      rw [(F.scalar_fields (p n) (hp n) κ hκ).2.1 (subset_closure hx)]
  have houter:∀T:Set E,IsCompact T→T⊆closure D.region\Set.range a→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|(Z n).u x|<ε:=by
    intro T hT hsub ε hε
    filter_upwards [selected_outer_unscaled_zero D _ hg F.B F.Ξ a ha F.outer_limit
      p hp hp₂ hpt κ T hT hsub ε hε] with n hn x hx
    rw [(F.scalar_fields (p n) (hp n) κ hκ).2.1 (hsub hx).1]
    exact hn x hx
  obtain ⟨θ,_,_,_,_,g,hgv,hg⟩:=concentrated_scalar_amplitude_gram D p hp₂ hpt Z a ha hmeasure houter
  exact ⟨M,hM,θ,g,hgv,hg⟩

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
