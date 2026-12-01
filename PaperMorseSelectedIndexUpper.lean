import PaperMorseSelectedHessianCap
import PaperMorseAmplitudeUpper
import PaperMorseSpectralAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators
namespace PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy
local notation "E" => PlanarPDE.Plane
variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
  {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)

theorem scalar_index_upper {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁) (hd:∀p hp,(F.B p hp).d=(F.A p hp).d)
    (hc:∀p hp κ,((F.A p hp).a (κ,F.Ξ p hp κ)).c=0)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hL:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) {l:ℕ}
    (hl:IsGreatest (PaperRelativeIndex.negativeDimensions (fun x=>MorseDirections.corePair (coordinateHessian L.toContinuousLinearMap x) x)) l):
    ∀ᶠp:ℝ in atTop,∀(hp:F.P≤p)(hp₂:2≤p),
      ∃d:ℕ,d≤N+l ∧ IsGreatest (PaperRelativeIndex.negativeDimensions
        (physicalQ D (F.scalarSolution p hp κ hκ) hp₂ hp₂)) d:=by
  classical
  obtain ⟨Q,hQ⟩:=F.bounded_modes_give_negative_hessian_space hholder hα hα₁ hk₀ hk hd hc L hL κ hκ
  by_contra hbad
  push Not at hbad
  obtain ⟨_,hρ,hH,hCg,hM,_,_⟩:=F.constants
  obtain ⟨hm,hσ,_,hη,_,_⟩:=F.parameters
  have hfail (n:ℕ):= (hbad.and_eventually (eventually_ge_atTop (max (n:ℝ) Q))).exists
  choose p hfail hpn using hfail
  choose hp hp₂ hn using hfail
  let Z:=fun n=>F.scalarSolution (p n) (hp n) κ hκ
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono (fun n=>(le_max_left _ _).trans (hpn n)) tendsto_natCast_atTop_atTop
  obtain ⟨R,hhi⟩:=actual_uniform_large_mode_bound D _ hg hholder hα hα₁ F.interval hk₀ hk hσ hm hρ hH hCg.le hη
    hM (isCompact_closedBall a F.R) F.inside
    (fun x hx i j hij=>(F.separate x hx i j hij).mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith)))
    F.B F.Ξ F.inner_limit p hp hp₂ hpt κ hκ Z (fun n=>(F.scalar_fields (p n) (hp n) κ hκ).2)
  have hlo:∀ᶠn in atTop,¬∃(s:Fin (l+1)→Energy D.isOpen)(mu:Fin (l+1)→ℝ),
      (∀j,1 < mu j ∧mu j≤R) ∧(∀j,weightU D (Z n) (hp₂ n) (s j)=mu j • s j) ∧
      (∀j,s j≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0):=by
    by_contra hb
    push Not at hb
    choose ψ hbad hψ using fun k:ℕ=>(hb.and_eventually (eventually_ge_atTop k)).exists
    choose s mu hmu he hs ho using hbad
    have hψt:Tendsto ψ atTop atTop:=tendsto_atTop_mono hψ tendsto_id
    have hu:=hQ (fun n=>p (ψ n)) (fun n=>hp (ψ n)) (fun n=>hp₂ (ψ n))
      (fun n=>(le_max_right _ _).trans (hpn (ψ n))) (hpt.comp hψt) (l+1)
      (fun j n=>s n j) (fun j n=>mu n j) R (fun j n=>(hmu n j).1) (fun j n=>(hmu n j).2)
      (fun j n=>he n j) (fun j n=>hs n j) ho
    exact (Nat.not_succ_le_self l) (hl.2 hu)
  obtain ⟨n,hH,hL₀⟩:=(hhi.and hlo).exists
  have hnd:ClassicalNondegenerate D (Z n):=by
    have h:=F.ndeg (p n) (hp n) κ
    simpa only [ClassicalNondegenerate,Z,scalarSolution,hκ,one_mul] using h
  obtain ⟨d,hd₁,hd₂⟩:=scalar_index_upper_of_mode_caps D hg (hp₂ n) (Z n) hnd R hH hL₀
  exact (hn n d hd₁) hd₂

end PlanarArxiv.BranchSeparation.SelectedPhysicalBranch
