import PaperUniqueReducedZeroOriginalFamily
import PaperActualReducedFamilyData
import PaperCorrectionClosedPair
import PaperActualParameterOperator
import PaperCoupledC1Continuity
import PaperNonlinearSameBranchC1FixedPoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same closed pair occurring in an actual C1 reduced family, with no
new choice of a weak solution or of a multiplier. -/
theorem ActualC1ReducedFamily.correction_closedPair_eq {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C p : ℝ} {χ : ℝ→ℝ} {K : Set (Fin N→E)}
    (A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (t : Icc k₀ k₁ × K) : (A.a t).closedPair=A.z t := by
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    change (A.a t).φ x=(A.z t).1 x
    rw [(A.ha t).1,closedDatumExtension_apply _ x x.property]
  · apply BoundedContinuousFunction.ext
    intro x
    change (A.a t).ψ x=(A.z t).2 x
    rw [(A.ha t).2.1,closedDatumExtension_apply _ x x.property]

/-- An already chosen C1 family is also the actual family used by the
construction-profile theorems. All data are kept literally equal. The
missing continuity of the correction derivatives follows from its real
coupled Poisson equations and continuous forcing. -/
theorem main_properties_same_reduced_family {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg)
    {K : Set (Fin N→E)} (hK : IsCompact K) (hsub : K⊆admissibleConfigurations N Ω)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0) :
    ∃P : ℝ,0<P ∧ ∀p≥P,
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∃B : ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Ccorr p χ K,
        B.d=A.d ∧ B.z=A.z ∧ B.c=A.c ∧
        (∀t x,B.correctedU t x=(A.d t).sumU x+(A.a t).φ x) ∧
        (∀t x,B.correctedV t x=(A.d t).sumV x+(A.a t).ψ x) := by
  classical
  obtain ⟨_G,_hGc,_hG,PI,hPI,hInv⟩ := actual_matching_solution_operator_continuous
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 (by linarith : η < m-2) hχb hχ hnear hcut
  obtain ⟨PB,hPB,hBack⟩ := actual_same_branch_background_continuous
    (ρ:=ρ) (Cg:=Cg) (Cr:=Cg) hΩ hb hg hJ hk₀ hk hH hK hsub
  refine ⟨PI+PB,by positivity,?_⟩
  intro p hp A
  obtain ⟨AU,AV,Q,hAU,hAV,hQ,hAB,hQeq,_hS,_hSpec⟩ :=
    hInv p (by linarith) A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le)
  obtain ⟨hUc,hVc,hRc⟩ :=
    hBack p (by linarith) A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le)
  let T := Icc k₀ k₁ × K
  have hpc : Continuous (fun t:T=>(A.d t).p) := by
    simpa only [A.hdp] using (continuous_const:Continuous (fun _:T=>p))
  have hκc : Continuous (fun t:T=>(A.d t).κ) := by
    simpa only [A.hdk,Function.comp_def] using
      (continuous_subtype_val.comp continuous_fst : Continuous (fun t:T=>(t.1:ℝ)))
  let F : T→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ) := fun t=>-(A.d t).closedResidual+
    closedNonlinearPair hb (A.d t).p ((A.d t).κ*(A.d t).p) (A.d t).hp (A.d t).hq
      (A.d t).closedV (A.d t).closedU (A.z t)
  have hFc : Continuous F := hRc.neg.add (closedNonlinearPair_family_continuous hb
    (fun t:T=>(A.d t).p) (fun t=>(A.d t).κ*(A.d t).p)
    (fun t=>(A.d t).hp) (fun t=>(A.d t).hq)
    (fun t=>(A.d t).closedV) (fun t=>(A.d t).closedU) A.z
    hpc (hκc.mul hpc) hVc hUc A.hz)
  have hsol (t:T) : (A.d t).Solution χ
      (closedDatumExtension (F t).1) (closedDatumExtension (F t).2)
      (closedDatumExtension (A.z t).1) (closedDatumExtension (A.z t).2) (A.c t) := by
    simpa only [A.correction_closedPair_eq t,(A.ha t).2.2] using
      (A.a t).closedPair_solution
  have hC1 (t₀:T) := continuous_coupled_family_C1_continuousAt hΩ hb hg
    AU AV (fun t=>(F t).1) (fun t=>(F t).2)
    (fun t=>(A.z t).1) (fun t=>(A.z t).2) Q A.c
    (fun t=>(A.d t).potentialU) (fun t=>(A.d t).potentialV)
    (fun t=>(A.d t).testingWeight χ)
    (fun t x=>(hAB t x).1) (fun t x=>(hAB t x).2) hQeq hsol
    (t₀:=t₀) hAU.continuousAt hAV.continuousAt hFc.fst.continuousAt hFc.snd.continuousAt
    A.hz.fst.continuousAt A.hz.snd.continuousAt (fun j=>(hQ j).continuousAt) A.hc.continuousAt
  let B : ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Ccorr p χ K := {
    d:=A.d,hdp:=A.hdp,hdk:=A.hdk,hdx:=A.hdx,htube:=A.htube,
    z:=A.z,c:=A.c,zContinuous:=A.hz,cContinuous:=A.hc,
    solution:=hsol,
    small:=fun t=>by simpa only [A.correction_closedPair_eq t] using (A.a t).closedPair_norm,
    multiplierSmall:=fun t=>by simpa only [(A.ha t).2.2] using (A.a t).multiplierSmall,
    zC1:=fun t=>(hC1 t).1 t,
    zC1continuous:=fun t=>(hC1 t).2 }
  refine ⟨B,rfl,rfl,rfl,?_,?_⟩
  · intro t x
    change (A.d t).sumU x+closedDatumExtension (A.z t).1 x=_
    rw [(A.ha t).1]
  · intro t x
    change (A.d t).sumV x+closedDatumExtension (A.z t).2 x=_
    rw [(A.ha t).2.1]

end PlanarArxiv.Construction
