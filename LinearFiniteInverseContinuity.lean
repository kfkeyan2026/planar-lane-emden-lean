import LinearFiniteSolutionOperator
import LinearFiniteClosedMaps
import LinearCoefficientOperatorContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
variable {X T:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace T]

private theorem finite_clm_prod_continuousAt {Y Z:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A:T→X→L[ℝ]Y} {B:T→X→L[ℝ]Z} {t:T}
    (hA:ContinuousAt A t) (hB:ContinuousAt B t) :
    ContinuousAt (fun s=>(A s).prod (B s)) t :=
  (ContinuousLinearMap.prodₗᵢ (E:=X) (F:=Y) (G:=Z) ℝ).continuous.continuousAt.comp (hA.prodMk hB)

theorem finiteBorderedCompactPart_continuousAt {ι:Type*} [Fintype ι] (G:X→L[ℝ]X)
    {A B:T→X→L[ℝ]X} {Q:T→(ι→ℝ)→L[ℝ]X} {O:T→(X×X)→L[ℝ](ι→ℝ)} {t:T}
    (hA:ContinuousAt A t) (hB:ContinuousAt B t) (hQ:ContinuousAt Q t) (hO:ContinuousAt O t) :
    ContinuousAt (fun s=>finiteBorderedCompactPart G (A s) (B s) (Q s) (O s)) t := by
  dsimp only [finiteBorderedCompactPart]
  apply finite_clm_prod_continuousAt
  · apply finite_clm_prod_continuousAt
    · exact continuousAt_const.clm_comp
        ((hA.clm_comp continuousAt_const).add (hQ.clm_comp continuousAt_const))
    · exact continuousAt_const.clm_comp
        ((hB.clm_comp continuousAt_const).add (hQ.clm_comp continuousAt_const))
  · exact continuousAt_const.sub (hO.clm_comp continuousAt_const)

/-- The same full solution operator, including every actual finite multiplier,
varies in operator norm. The kernel premise is explicitly at the base point. -/
theorem finiteSolutionOperator_continuousAt [CompleteSpace X] {ι:Type*} [Fintype ι]
    (G:X→L[ℝ]X) (hG:IsCompactOperator G)
    {A B:T→X→L[ℝ]X} {Q:T→(ι→ℝ)→L[ℝ]X} {O:T→(X×X)→L[ℝ](ι→ℝ)} {t:T}
    (hA:ContinuousAt A t) (hB:ContinuousAt B t) (hQ:ContinuousAt Q t) (hO:ContinuousAt O t)
    (hker:∀u v c,u=G (A t v+Q t c)→v=G (B t u+Q t c)→O t (u,v)=0→u=0 ∧ v=0 ∧ c=0) :
    ContinuousAt (fun s=>finiteSolutionOperator G (A s) (B s) (Q s) (O s)) t := by
  let K:=fun s=>finiteBorderedCompactPart G (A s) (B s) (Q s) (O s)
  have hk:∀z,K t z=z→z=0 := by
    rintro ⟨⟨u,v⟩,c⟩ hz
    have hu:=congrArg (fun z:(X×X)×(ι→ℝ)=>z.1.1) hz
    have hv:=congrArg (fun z:(X×X)×(ι→ℝ)=>z.1.2) hz
    have hc:=congrArg (fun z:(X×X)×(ι→ℝ)=>z.2) hz
    change G (A t v+Q t c)=u at hu
    change G (B t u+Q t c)=v at hv
    change c-O t (u,v)=c at hc
    obtain ⟨hu0,hv0,hc0⟩:=hker u v c hu.symm hv.symm (sub_eq_self.mp hc)
    simp only [hu0,hv0,hc0,Prod.mk_zero_zero]
  exact (compact_resolvent_continuousAt
    (finiteBorderedCompactPart_continuousAt G hA hB hQ hO)
    (finiteBorderedCompactPart_isCompact G _ _ _ _ hG) hk).clm_comp continuousAt_const

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem finiteClosedSource_continuousAt {Ω:Set E} {ι:Type*} [Fintype ι]
    {q:T→ι→closure Ω →ᵇ ℝ} {t:T} (hq:∀j,ContinuousAt (fun s=>q s j) t) :
    ContinuousAt (fun s=>finiteClosedSource (q s)) t := by
  apply tendsto_finsetSum
  intro j _
  exact (ContinuousLinearMap.smulRightL ℝ (ι→ℝ) (closure Ω →ᵇ ℝ)
    (ContinuousLinearMap.proj j)).continuous.continuousAt.comp (hq j)

theorem finiteClosedOrthogonality_continuousAt {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {ι:Type*} [Fintype ι] {q:T→ι→closure Ω →ᵇ ℝ} {t:T}
    (hq:∀j,ContinuousAt (fun s=>q s j) t) :
    ContinuousAt (fun s=>finiteClosedOrthogonality hΩ hb (q s)) t := by
  classical
  have he:∀s,finiteClosedOrthogonality hΩ hb (q s)=
      ∑j,(ContinuousLinearMap.single ℝ (fun _ : ι=>ℝ) j).comp
        ((closedWeightedIntegralCLM hΩ hb (q s j)).comp
          (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)+
            ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ))) := by
    intro s
    apply ContinuousLinearMap.ext
    intro x
    funext j
    simp [finiteClosedOrthogonality,ContinuousLinearMap.single_apply,Pi.single_apply,Finset.sum_add_distrib]
  simp_rw [he]
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_const.clm_comp
  exact ((closedWeightedIntegralCLM hΩ hb).continuous.continuousAt.comp (hq j)).clm_comp continuousAt_const

theorem finite_closed_solution_operator_continuousAt {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {ι:Type*} [Fintype ι] (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:IsCompactOperator G)
    {a b:T→closure Ω →ᵇ ℝ} {q:T→ι→closure Ω →ᵇ ℝ} {t:T}
    (ha:ContinuousAt a t) (hb':ContinuousAt b t) (hq:∀j,ContinuousAt (fun s=>q s j) t)
    (hker:∀u v c,u=G (a t*v+finiteClosedSource (q t) c)→
      v=G (b t*u+finiteClosedSource (q t) c)→
      finiteClosedOrthogonality hΩ hb (q t) (u,v)=0→u=0 ∧ v=0 ∧ c=0) :
    ContinuousAt (fun s=>finiteSolutionOperator G
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (a s))
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (b s))
      (finiteClosedSource (q s)) (finiteClosedOrthogonality hΩ hb (q s))) t := by
  exact finiteSolutionOperator_continuousAt G hG
    ((ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ)).continuous.continuousAt.comp ha)
    ((ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ)).continuous.continuousAt.comp hb')
    (finiteClosedSource_continuousAt hq) (finiteClosedOrthogonality_continuousAt hΩ hb hq) hker

end RadialPower.ProjectedLinear
