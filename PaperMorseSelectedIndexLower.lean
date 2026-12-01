import PaperMorseSelectedAmplitudeGram
import PaperMorseTangentGramLimit
import PaperMorseTangentAmplitudeCross
import PaperMorseNegativeCoordinateTests
import PaperMorseConfigurationCoordinates
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy RadialPower RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

/-- The same actual scalar solution has the amplitude directions plus
every negative direction of the original interaction Hessian. -/
theorem scalar_index_lower {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hc:∀p hp κ,((F.A p hp).a (κ,F.Ξ p hp κ)).c=0)
    (L:(Fin N→E)→L[ℝ](Fin N→E))
    (hL:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg) L a)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) {l:ℕ}
    (hl:l∈PaperRelativeIndex.negativeDimensions (fun x=>MorseDirections.corePair (coordinateHessian L x) x)):
    ∀ᶠp:ℝ in atTop,∀(hp:F.P≤p)(hp₂:2≤p),
      N+l∈PaperRelativeIndex.negativeDimensions (physicalQ D (F.scalarSolution p hp κ hκ) hp₂ hp₂):=by
  classical
  obtain ⟨hR,hρ,hH,hCg,hM,_,_⟩:=F.constants
  obtain ⟨hm,hσ,hσ₂,hη,hη₁,hηm⟩:=F.parameters
  obtain ⟨G,P,hB⟩:=F.tangent_family hholder hα hα₁ hk₀ hk
  obtain ⟨ζ,hζ,hζabs,hζone,hζcut⟩:=exists_unique_zero_transport_cutoff hρ
  by_contra hbad
  push Not at hbad
  have hfail(n:ℕ):=(hbad.and_eventually (eventually_ge_atTop (max (n:ℝ) P))).exists
  choose p hfail hpn using hfail
  choose hp hp₂ hn using hfail
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono
    (fun n=>(le_max_left _ _).trans (hpn n)) tendsto_natCast_atTop_atTop
  let Z:=fun n=>F.scalarSolution (p n) (hp n) κ hκ
  let B:=fun n=>Classical.choice (hB (p n) (hp n) ((le_max_right _ _).trans (hpn n)))
  let ξ:=fun n=>F.Ξ (p n) (hp n) κ
  have hin(n:ℕ):(ξ n:Fin N→E)∈interior (closedBall a F.R):=by
    simpa only [interior_closedBall a hR.ne'] using F.center_in_ball (p n) (hp n) κ
  have hfields:=fun n=>(F.scalar_fields (p n) (hp n) κ hκ).1
  obtain ⟨s,_,hpair,hss⟩:=actual_mean_tangent_gram D _ hg hholder hα hα₁ F.interval hk₀ hk hm hρ hH
    hCg.le hM (isCompact_closedBall a F.R) F.admissible F.inside F.separate hσ hσ₂ hη hη₁ hηm
    F.cutoffRange F.cutoff_two F.cutoffNear F.cutoffOne F.cutoffZero hζ hζabs hζone hζcut
    p hpt (fun n=>F.A (p n) (hp n)) (fun _=>G) B κ ξ hin hκ (fun n=>hc _ _ _) hp₂ Z hfields
    (F.center_tendsto hp hpt κ)
  obtain ⟨M,hMpos,θ,g,hgv,hgg⟩:=F.scalar_amplitude_gram p hp hp₂ hpt κ hκ
  let S:=fun n=>groundStateSchur D (Z n) (hp₂ n) (hp₂ n)
  have hS:∀n,(S n).IsSymmetric:=by
    intro n x y
    dsimp only [S]
    rw [scalar_schur_operator D (hp₂ n) (Z n)]
    change inner ℝ (x-weightU D (Z n) (hp₂ n) x) y=inner ℝ x (y-weightU D (Z n) (hp₂ n) y)
    rw [inner_sub_left,inner_sub_right]
    exact congrArg (fun z:ℝ=>inner ℝ x y-z)
      ((weights_selfAdjoint D (Z n) (hp₂ n) (hp₂ n)).2.isSymmetric x y)
  have hcross(i:Fin N)(ν:Fin N×Fin 2):Tendsto (fun n=>inner ℝ (S n (g n i)) (p n • s n ν))
      atTop (𝓝 0):=by
    have hh:=actual_mean_amplitude_cross_zero D _ hg hholder hα hα₁ F.interval hk₀ hk hm hρ hH
      hCg.le hM (isCompact_closedBall a F.R) F.admissible F.inside F.separate hσ hσ₂ hη hη₁ hηm
      F.cutoffRange F.cutoff_two F.cutoffNear F.cutoffOne F.cutoffZero hζ hζabs hζone hζcut
      p hpt (fun n=>F.A (p n) (hp n)) (fun _=>G) B κ ξ hin hκ (fun n=>hc _ _ _) hp₂ Z hfields
      (F.center_tendsto hp hpt κ) (θ i) (fun n=>g n i) (fun n=>s n ν) ν (fun n=>hgv n i)
      (fun n=>hpair n ν)
    apply hh.congr'
    exact Eventually.of_forall fun n=>(hS n _ _).trans (real_inner_comm _ _)
  have hpos:=canonical_outer_coefficients_pos (hk₀.trans_le κ.property.1)
  have ht:=MorseDirections.negative_dimension_of_amplitude_coordinate_gram S hS g
    (fun n ν=>p n • s n ν) (fun _=>M) (fun _=>hMpos) (coordinateHessian L)
    (div_pos (mul_pos hpos.1 hpos.2) (by norm_num : (0:ℝ)<2)) hl hgg
    (by intro ν β;simpa only [coordinateHessian_apply,hL.fderiv] using hss ν β) hcross
  obtain ⟨n,hnn⟩:=ht.exists
  apply hn n
  have he:physicalQ D (Z n) (hp₂ n) (hp₂ n)=fun x=>inner ℝ (S n x) x:=
    funext (physicalQ_eq_schur D (Z n) (hp₂ n) (hp₂ n))
  rwa [he]

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
