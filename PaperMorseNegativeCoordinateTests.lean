import PaperMorseBlockGram
import PaperMorseNativeHessianCount
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BigOperators InnerProductSpace
namespace PlanarArxiv.MorseDirections

theorem negative_dimension_of_amplitude_coordinate_gram
    {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι:Type*} [Fintype ι] [DecidableEq ι] {N L:ℕ}
    (F:ℕ→H→L[ℝ]H) (hF:∀n,(F n).IsSymmetric)
    (a:ℕ→Fin N→H) (t:ℕ→ι→H) (M:Fin N→ℝ) (hM:∀i,0<M i)
    (A:(ι→ℝ)→ₗ[ℝ](ι→ℝ)) {c:ℝ} (hc:0<c)
    (hL:L∈PaperRelativeIndex.negativeDimensions (fun x=>corePair (A x) x))
    (haa:∀i j,Tendsto (fun n=>inner ℝ (F n (a n i)) (a n j)) atTop (𝓝 (if i=j then -M i else 0)))
    (htt:∀i j,Tendsto (fun n=>inner ℝ (F n (t n i)) (t n j)) atTop (𝓝 (c*A (Pi.single i 1) j)))
    (hat:∀i j,Tendsto (fun n=>inner ℝ (F n (a n i)) (t n j)) atTop (𝓝 0)):
    ∀ᶠn in atTop,N+L∈PaperRelativeIndex.negativeDimensions (fun x=>inner ℝ (F n x) x):=by
  classical
  obtain ⟨V,hV,hdim⟩:=hL
  let b:=Module.finBasisOfFinrankEq ℝ V hdim
  let v:=fun i:Fin L=>(b i:ι→ℝ)
  let T:=fun n j=>∑i,v j i • t n i
  let B:=fun i j=>c*corePair (A (v i)) (v j)
  have hmatrix(x y:ι→ℝ):
      (∑i,∑j,x i*y j*(c*A (Pi.single i 1) j))=c*corePair (A x) y:=by
    rw [←corePair_matrix_columns A x y]
    simp only [corePair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ht(i j:Fin L):Tendsto (fun n=>inner ℝ (F n (T n i)) (T n j)) atTop (𝓝 (B i j)):=by
    have hh:=tendsto_finsetSum Finset.univ (fun k _=>tendsto_finsetSum Finset.univ
      (fun l _=>(htt k l).const_mul (v i k*v j l)))
    rw [hmatrix] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n=>by
      simp only [T,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
  have hx(i:Fin N)(j:Fin L):Tendsto (fun n=>inner ℝ (F n (a n i)) (T n j)) atTop (𝓝 0):=by
    have hh:=tendsto_finsetSum Finset.univ (fun k _=>(hat i k).const_mul (v j k))
    simpa only [T,inner_sum,inner_smul_right,mul_zero,Finset.sum_const_zero] using hh
  have hneg:∀x:Fin L→ℝ,x≠0→finiteGramForm B x<0:=by
    intro x hx
    let z:V:=∑i,x i • b i
    have hz:z≠0:=by
      intro hz
      apply hx
      funext i
      have hh:=congrFun (b.repr_sum_self x) i
      change b.repr z i=x i at hh
      rw [hz] at hh
      simpa using hh.symm
    have hval:(z:ι→ℝ)=∑i,x i • v i:=by simp only [z,Submodule.coe_sum,Submodule.coe_smul,v]
    have he:finiteGramForm B x=c*corePair (A (z:ι→ℝ)) (z:ι→ℝ):=by
      rw [hval,map_sum]
      simp only [map_smul,corePair_sum_left,Finset.mul_sum,finiteGramForm]
      apply Finset.sum_congr rfl
      intro i _
      rw [corePair_comm (A (v i)),corePair_sum_left,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [corePair_comm (v j)]
      dsimp only [B]
      ring
    rw [he]
    exact mul_neg_of_pos_of_neg hc (hV (z:ι→ℝ) z.property (fun h=>hz (Subtype.ext h)))
  exact negative_dimension_of_two_gram_blocks F hF a T M hM B hneg haa ht hx

end PlanarArxiv.MorseDirections
