import PaperMorseCoordinateInertia

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.MorseDirections
variable {ι τ:Type*} [Fintype ι] [Fintype τ]

theorem corePair_comm (x y:ι→ℝ):corePair x y=corePair y x:=by
  unfold corePair
  exact Finset.sum_congr rfl fun i _=>mul_comm _ _

theorem corePair_sum_left (a:τ→ℝ) (v:τ→ι→ℝ) (w:ι→ℝ):
    corePair (∑j,a j • v j) w=∑j,a j*corePair (v j) w:=by
  simp only [corePair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Global weighted orthogonality of distinct physical modes gives
a negative subspace for the original finite interaction Hessian. -/
theorem native_translation_count (H:(ι→ℝ)→ₗ[ℝ](ι→ℝ)) (d:ι→ℝ)
    (hd:∀i,0<d i) (v:τ→ι→ℝ) (s:τ→ℝ) {c:ℝ} (hc:0<c)
    (hv:∀j,v j≠0) (hs:∀j,s j<0) (hort:∀i j,i≠j→corePair (v i) (v j)=0)
    (hrow:∀j x,s j*corePair (fun i=>v j i/d i) x=c*corePair (H x) (coreScale d (v j))):
    Fintype.card τ∈PaperRelativeIndex.negativeDimensions (fun x=>corePair (H x) x):=by
  classical
  let D:=fun j=>coreScale d (v j)
  have hpair (j k:τ):c*corePair (H (D k)) (D j)=s j*corePair (v j) (v k):=by
    rw [←hrow j (D k)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change v j i/d i*(d i*v k i)=v j i*v k i
    field_simp [(hd i).ne']
  have hneg (j:τ):corePair (H (D j)) (D j)<0:=
    neg_of_mul_neg_right ((hpair j j).symm ▸ mul_neg_of_neg_of_pos (hs j) (corePair_self_pos (hv j))) hc.le
  have hzero (j k:τ) (h:j≠k):corePair (H (D k)) (D j)=0:=by
    have hh:=hpair j k
    rw [hort j k h,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc.ne'
  let T:(τ→ℝ)→ₗ[ℝ](ι→ℝ):={
    toFun:=fun a=>∑j,a j • D j
    map_add':=by intro a b;simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul':=by intro a x;simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]}
  have he (a:τ→ℝ):corePair (H (T a)) (T a)=∑j,(a j)^2*corePair (H (D j)) (D j):=by
    change corePair (H (∑j,a j • D j)) (∑j,a j • D j)=_
    rw [map_sum]
    simp only [map_smul,corePair_sum_left]
    apply Finset.sum_congr rfl
    intro j _
    rw [corePair_comm,corePair_sum_left,Finset.sum_eq_single j]
    · rw [corePair_comm (D j)];ring
    · intro k _ hkj
      rw [corePair_comm (D k),hzero k j hkj,mul_zero]
    · simp
  let q:=fun a=>corePair (H (T a)) (T a)
  have hmem:Fintype.card τ∈PaperRelativeIndex.negativeDimensions q:=by
    refine ⟨⊤,?_,by simp⟩
    intro a _ ha
    obtain ⟨j,hj⟩:=Function.ne_iff.mp ha
    change corePair (H (T a)) (T a)<0
    rw [he]
    exact Finset.sum_neg' (fun j _=>mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg j).le)
      ⟨j,Finset.mem_univ _,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hj) (hneg j)⟩
  exact PaperRelativeIndex.negativeDimensions_subset_of_le q _ T
    (by simp [corePair]) (fun _=>le_rfl) hmem

end PlanarArxiv.MorseDirections
