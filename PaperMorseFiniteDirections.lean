import PaperRelativeIndex

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set ContinuousLinearMap
open scoped BigOperators InnerProductSpace
namespace PlanarArxiv.MorseDirections
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pairwise orthogonal negative directions for a real operator form give
an actual negative subspace of their cardinality. No spectral theorem is
needed, and linear independence follows from negativity itself. -/
theorem negative_dimension_of_orthogonal_family {N:ℕ}
    (F:H→L[ℝ]H) (g:Fin N→H)
    (hneg:∀i,inner ℝ (F (g i)) (g i)<0)
    (hoff:∀i j,i≠j→inner ℝ (F (g i)) (g j)=0):
    N∈PaperRelativeIndex.negativeDimensions (fun x=>inner ℝ (F x) x):=by
  classical
  let T:(Fin N→ℝ)→ₗ[ℝ]H:={
    toFun:=fun a=>∑i,a i • g i
    map_add':=by intro a b;simp only[Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul':=by intro a b;simp only[Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]}
  let q:=fun a:Fin N→ℝ=>inner ℝ (F (T a)) (T a)
  have hq (a:Fin N→ℝ):q a=∑i,(a i)^2*inner ℝ (F (g i)) (g i):=by
    dsimp only[q,T,LinearMap.coe_mk,AddHom.coe_mk]
    simp only[map_sum,map_smul,inner_sum, sum_inner,inner_smul_left,inner_smul_right,
      RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intro i hi
    rw[Finset.sum_eq_single i]
    · ring
    · intro j hj hij
      rw[hoff j i hij]
      ring
    · simp
  have hstrict:∀a:Fin N→ℝ,a≠0→q a<0:=by
    intro a ha
    obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
    rw[hq]
    apply Finset.sum_neg'
    · intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg j).le
    · exact ⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (hneg i)⟩
  have hmem:N∈PaperRelativeIndex.negativeDimensions q:=by
    refine ⟨⊤,fun x _ hx=>hstrict x hx,?_⟩
    simp
  exact PaperRelativeIndex.negativeDimensions_subset_of_le q (fun x=>inner ℝ (F x) x) T
    (by simp) (fun _=>le_rfl) hmem

end PlanarArxiv.MorseDirections
