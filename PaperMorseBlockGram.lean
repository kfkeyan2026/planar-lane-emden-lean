import PaperMorseNegativeGramLimit
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace BigOperators
namespace PlanarArxiv.MorseDirections

/-- Adding localized amplitude directions and true tangent directions with
vanishing cross terms produces one negative test space of the summed dimension. -/
theorem negative_dimension_of_two_gram_blocks
    {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N L:ℕ} (F:ℕ→H→L[ℝ]H) (hF:∀n,(F n).IsSymmetric)
    (a:ℕ→Fin N→H) (t:ℕ→Fin L→H) (M:Fin N→ℝ) (hM:∀i,0<M i)
    (B:Fin L→Fin L→ℝ)
    (hB:∀x:Fin L→ℝ,x≠0→finiteGramForm B x<0)
    (haa:∀i j,Tendsto (fun n=>inner ℝ (F n (a n i)) (a n j))
      atTop (𝓝 (if i=j then -M i else 0)))
    (htt:∀i j,Tendsto (fun n=>inner ℝ (F n (t n i)) (t n j)) atTop (𝓝 (B i j)))
    (hat:∀i j,Tendsto (fun n=>inner ℝ (F n (a n i)) (t n j)) atTop (𝓝 0)):
    ∀ᶠn in atTop,N+L∈PaperRelativeIndex.negativeDimensions (fun x=>inner ℝ (F n x) x):=by
  classical
  let s:=fun n=>Sum.elim (a n) (t n)
  let C:(Fin N⊕Fin L)→(Fin N⊕Fin L)→ℝ:=fun i j=>
    match i,j with
    | .inl i,.inl j=>if i=j then -M i else 0
    | .inr i,.inr j=>B i j
    | _,_=>0
  have hlim:∀i j,Tendsto (fun n=>inner ℝ (F n (s n i)) (s n j)) atTop (𝓝 (C i j)):=by
    intro i j
    cases i with
    | inl i=>cases j with
      | inl j=>exact haa i j
      | inr j=>exact hat i j
    | inr i=>cases j with
      | inr j=>exact htt i j
      | inl j=>
        have he(n:ℕ):inner ℝ (F n (t n i)) (a n j)=inner ℝ (F n (a n j)) (t n i):=
          (hF n _ _).trans (real_inner_comm _ _)
        simpa only [s,Sum.elim_inr,Sum.elim_inl,he] using hat j i
  have hneg:∀x:Fin N⊕Fin L→ℝ,x≠0→finiteGramForm C x<0:=by
    intro x hx
    have he:finiteGramForm C x=(∑i:Fin N,(x (.inl i))^2*(-M i))+
        finiteGramForm B (fun j=>x (.inr j)):=by
      simp [finiteGramForm,C,Fintype.sum_sum_type,pow_two,mul_assoc]
    rw [he]
    have hleft:(∑i:Fin N,(x (.inl i))^2*(-M i))≤0:=
      Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr (hM i).le))
    by_cases hr:(fun j:Fin L=>x (.inr j))=0
    · have hright:finiteGramForm B (fun j=>x (.inr j))=0:=by rw [hr];simp [finiteGramForm]
      rw [hright,add_zero]
      have hex:∃i:Fin N,x (.inl i)≠0:=by
        by_contra hn
        push Not at hn
        apply hx
        funext i
        cases i with
        | inl i=>exact hn i
        | inr i=>exact congrFun hr i
      obtain ⟨i,hi⟩:=hex
      exact Finset.sum_neg' (fun j _=>mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr (hM j).le))
        ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (neg_neg_of_pos (hM i))⟩
    · exact add_neg_of_nonpos_of_neg hleft (hB _ hr)
  simpa only [Fintype.card_sum,Fintype.card_fin] using physical_negative_dimension_of_gram_limit F s C hlim hneg

end PlanarArxiv.MorseDirections
