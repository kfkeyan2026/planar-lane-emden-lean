import LinearBorderedFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ProjectedLinear
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- The actual bordered compact perturbation keeps a single common multiplier
source in both components and one finite-dimensional orthogonality map. -/
def finiteBorderedCompactPart {ι : Type*} [Fintype ι] (G A B : X →L[ℝ] X)
    (Q : (ι → ℝ) →L[ℝ] X) (O : (X×X) →L[ℝ] (ι → ℝ)) :
    ((X×X)×(ι→ℝ)) →L[ℝ] ((X×X)×(ι→ℝ)) :=
  let F := ContinuousLinearMap.fst ℝ (X×X) (ι→ℝ)
  let C := ContinuousLinearMap.snd ℝ (X×X) (ι→ℝ)
  let U := (ContinuousLinearMap.fst ℝ X X).comp F
  let V := (ContinuousLinearMap.snd ℝ X X).comp F
  ((G.comp (A.comp V+Q.comp C)).prod (G.comp (B.comp U+Q.comp C))).prod
    (C-O.comp F)

theorem finiteBorderedCompactPart_apply {ι : Type*} [Fintype ι] (G A B : X →L[ℝ] X)
    (Q : (ι→ℝ) →L[ℝ] X) (O : (X×X) →L[ℝ] (ι→ℝ))
    (u v : X) (c : ι→ℝ) :
    finiteBorderedCompactPart G A B Q O ((u,v),c)=
      ((G (A v+Q c),G (B u+Q c)),c-O (u,v)) := rfl

theorem finiteBorderedCompactPart_isCompact {ι : Type*} [Fintype ι] (G A B : X →L[ℝ] X)
    (Q : (ι→ℝ) →L[ℝ] X) (O : (X×X) →L[ℝ] (ι→ℝ))
    (hG : IsCompactOperator G) : IsCompactOperator (finiteBorderedCompactPart G A B Q O) := by
  dsimp only [finiteBorderedCompactPart]
  apply compact_clm_pair
  · apply compact_clm_pair <;> exact hG.comp_clm _
  · exact isCompactOperator_of_locallyCompactSpace_dom _

/-- Fredholm on an arbitrary finite coefficient index, so the literal
center-coordinate product can be retained without any reindexing. -/
theorem finite_bordered_fredholm_unique [CompleteSpace X] {ι : Type*} [Fintype ι]
    (G A B : X →L[ℝ] X) (Q : (ι→ℝ) →L[ℝ] X)
    (O : (X×X) →L[ℝ] (ι→ℝ)) (hG : IsCompactOperator G)
    (hker : ∀u v c,u=G (A v+Q c) → v=G (B u+Q c) → O (u,v)=0 →
      u=0 ∧ v=0 ∧ c=0) (h1 h2 : X) :
    ∃! z : (X×X)×(ι→ℝ),
      z.1.1=G (A z.1.2+Q z.2)+h1 ∧ z.1.2=G (B z.1.1+Q z.2)+h2 ∧ O z.1=0 := by
  let K := finiteBorderedCompactPart G A B Q O
  have hk : ∀z,K z=z → z=0 := by
    rintro ⟨⟨u,v⟩,c⟩ hz
    have he1 := congrArg (fun z : (X×X)×(ι→ℝ) => z.1.1) hz
    have he2 := congrArg (fun z : (X×X)×(ι→ℝ) => z.1.2) hz
    have he3 := congrArg (fun z : (X×X)×(ι→ℝ) => z.2) hz
    change G (A v+Q c)=u at he1
    change G (B u+Q c)=v at he2
    change c-O (u,v)=c at he3
    have ho : O (u,v)=0 := sub_eq_self.mp he3
    obtain ⟨hu,hv,hc⟩ := hker u v c he1.symm he2.symm ho
    simp [hu,hv,hc]
  have hbij := compact_fixed_point_inverse K (finiteBorderedCompactPart_isCompact G A B Q O hG) hk
  have heq (z : (X×X)×(ι→ℝ)) : z-K z=((h1,h2),0) ↔
      z.1.1=G (A z.1.2+Q z.2)+h1 ∧ z.1.2=G (B z.1.1+Q z.2)+h2 ∧ O z.1=0 := by
    rcases z with ⟨⟨u,v⟩,c⟩
    simp only [K,finiteBorderedCompactPart_apply,Prod.mk_sub_mk,Prod.mk.injEq,sub_sub_cancel]
    constructor
    · rintro ⟨⟨h1',h2'⟩,h3⟩
      exact ⟨(sub_eq_iff_eq_add.mp h1').trans (add_comm _ _),
        (sub_eq_iff_eq_add.mp h2').trans (add_comm _ _),h3⟩
    · rintro ⟨h1',h2',h3⟩
      exact ⟨⟨sub_eq_iff_eq_add.mpr (h1'.trans (add_comm _ _)),
        sub_eq_iff_eq_add.mpr (h2'.trans (add_comm _ _))⟩,h3⟩
  obtain ⟨z,hz⟩ := hbij.2 ((h1,h2),0)
  exact ⟨z,(heq z).mp hz,fun w hw => hbij.1 (((heq w).mpr hw).trans hz.symm)⟩

end RadialPower.ProjectedLinear
