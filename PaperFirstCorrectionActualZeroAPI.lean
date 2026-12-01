import FirstCorrectionActualZeroAPI
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualFamily
import PaperReducedActualForceZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A zero of the literal finite-coefficient normalized force is a zero
of the original physical force of that same actual correction. -/
theorem actual_refined_zero_raw {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C B b p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K)
    (hbpos:0<b) (κ:Icc k₀ k₁) (ξ:K) (hz:A.F κ ξ=0) (i:Fin N) :
    nonlinearForce p ((κ:ℝ)*p) (fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x)
      (fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x) (ξ.val i) (3*ρ)=0 := by
  have hh:=congrFun hz i
  rw [A.normalized_eq κ] at hh
  change (exactOuterAlpha p κ (A.Zm κ ξ i).1 (A.Zm κ ξ i).2 (A.hp κ) (A.hq κ)*
    exactOuterBeta p κ (A.Zm κ ξ i).1 (A.Zm κ ξ i).2 (A.hp κ) (A.hq κ))⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p) (A.uf κ ξ) (A.vf κ ξ) (ξ.val i) (3*ρ))=0 at hh
  have hw:=A.weights κ ξ ξ.property i
  have hco:=inv_ne_zero (mul_ne_zero (hbpos.trans_le hw.1).ne' (hbpos.trans_le hw.2.1).ne')
  have hpne:p≠0:=(zero_lt_one.trans (A.hp κ)).ne'
  have hraw:=((smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hco)).resolve_left (pow_ne_zero 2 hpne))
  rw [A.force_eq κ ξ i] at hraw
  exact hraw

/-- The genuine Gram identity removes all original multipliers at every
selected zero of the same refined family, after one uniform threshold. -/
theorem actual_refined_zero_multipliers {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C B b:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H) (hρ:0<ρ) (hCg:0≤Cg)
    (hm:2 < m) (hη:0<η) (hCc:0≤Ccorr) (hbpos:0<b)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hcut:∀s,2*ρ ≤ s → χ s=0)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P:ℝ,0<P ∧ ∀p:ℝ,P≤p→
      ∀A:ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,A.F κ ξ=0→∀j:Fin N×Fin 2,(A.a (κ,ξ)).c j=0 := by
  obtain ⟨P,hP,hzero⟩:=actual_nonlinear_force_zero_iff_uniform
    (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (K:=K) (C:=Ccorr)
    hk₀ hk hH hρ hCg hCg hm hη hCc hχ hnear hχ01 hcut
  refine ⟨P,hP,?_⟩
  intro p hp A κ ξ hz j
  have hraw:=actual_refined_zero_raw A hbpos κ ξ hz j.1
  have hh:=hzero (A.d (κ,ξ)) (by rw [A.hdp]; exact hp)
    (hinside _ (A.d (κ,ξ)).hξ) (hsep _ (A.d (κ,ξ)).hξ) (A.a (κ,ξ)) j.1
  apply hh.mp _ j.2
  simpa only [A.hdp,A.hdk,A.hdx] using hraw

end PlanarArxiv.Construction
