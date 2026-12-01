import LinearFintypeBorderedFredholm
import LinearParameterInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RadialPower.ProjectedLinear
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {ι:Type*} [Fintype ι]

/-- The forcing is first sent through the actual Dirichlet map, then the
entire bordered inverse yields both solution components and all multipliers. -/
def finiteSolutionOperator (G A B:X→L[ℝ]X) (Q:(ι→ℝ)→L[ℝ]X)
    (O:(X×X)→L[ℝ](ι→ℝ)) : (X×X)→L[ℝ]((X×X)×(ι→ℝ)) :=
  (Ring.inverse (1-finiteBorderedCompactPart G A B Q O)).comp
    ((G.prodMap G).prod (0:(X×X)→L[ℝ](ι→ℝ)))

def finitePairSolutionOperator (G A B:X→L[ℝ]X) (Q:(ι→ℝ)→L[ℝ]X)
    (O:(X×X)→L[ℝ](ι→ℝ)) : (X×X)→L[ℝ](X×X) :=
  (ContinuousLinearMap.fst ℝ (X×X) (ι→ℝ)).comp (finiteSolutionOperator G A B Q O)

theorem finite_solution_operator_spec (G A B:X→L[ℝ]X) (Q:(ι→ℝ)→L[ℝ]X)
    (O:(X×X)→L[ℝ](ι→ℝ)) (hG:IsCompactOperator G)
    (hker:∀u v c,u=G (A v+Q c)→v=G (B u+Q c)→O (u,v)=0→u=0 ∧ v=0 ∧ c=0)
    (f g:X) :
    let z:=finiteSolutionOperator G A B Q O (f,g)
    (z.1.1=G (A z.1.2+Q z.2)+G f ∧
      z.1.2=G (B z.1.1+Q z.2)+G g ∧ O z.1=0) ∧
    ∀w:(X×X)×(ι→ℝ),
      w.1.1=G (A w.1.2+Q w.2)+G f →
      w.1.2=G (B w.1.1+Q w.2)+G g →O w.1=0→w=z := by
  let K:=finiteBorderedCompactPart G A B Q O
  have hk:∀z,K z=z→z=0 := by
    rintro ⟨⟨u,v⟩,c⟩ hz
    have hu:=congrArg (fun z:(X×X)×(ι→ℝ)=>z.1.1) hz
    have hv:=congrArg (fun z:(X×X)×(ι→ℝ)=>z.1.2) hz
    have hc:=congrArg (fun z:(X×X)×(ι→ℝ)=>z.2) hz
    change G (A v+Q c)=u at hu
    change G (B u+Q c)=v at hv
    change c-O (u,v)=c at hc
    obtain ⟨hu0,hv0,hc0⟩:=hker u v c hu.symm hv.symm (sub_eq_self.mp hc)
    simp only [hu0,hv0,hc0,Prod.mk_zero_zero]
  have hh:=(compact_resolvent_solves K
    (finiteBorderedCompactPart_isCompact G A B Q O hG) hk ((G f,G g),0)).1
  let z:=finiteSolutionOperator G A B Q O (f,g)
  change z-K z=((G f,G g),0) at hh
  have hz:z.1.1=G (A z.1.2+Q z.2)+G f ∧
      z.1.2=G (B z.1.1+Q z.2)+G g ∧ O z.1=0 := by
    have hu:=congrArg (fun w:(X×X)×(ι→ℝ)=>w.1.1) hh
    have hv:=congrArg (fun w:(X×X)×(ι→ℝ)=>w.1.2) hh
    have hc:=congrArg (fun w:(X×X)×(ι→ℝ)=>w.2) hh
    change z.1.1-G (A z.1.2+Q z.2)=G f at hu
    change z.1.2-G (B z.1.1+Q z.2)=G g at hv
    change z.2-(z.2-O z.1)=0 at hc
    rw [sub_sub_cancel] at hc
    exact ⟨(sub_eq_iff_eq_add.mp hu).trans (add_comm _ _),
      (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _),hc⟩
  refine ⟨hz,?_⟩
  intro w hwU hwV hwO
  obtain ⟨v,_hv,hunique⟩:=finite_bordered_fredholm_unique G A B Q O hG hker (G f) (G g)
  exact (hunique w ⟨hwU,hwV,hwO⟩).trans (hunique z hz).symm

end RadialPower.ProjectedLinear
