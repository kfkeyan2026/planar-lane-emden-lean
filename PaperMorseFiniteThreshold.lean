import PaperMorseScalarSpectrum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set ContinuousLinearMap
open scoped InnerProductSpace BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PaperRelativeIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite orthonormal eigenfamily gives the exact quadratic expansion,
including the genuine orthogonal remainder. -/
theorem finite_eigenfamily_form_split {d : ℕ} (W : H →L[ℝ] H)
    (hsym : W.IsSymmetric) (g : Fin d → H) (hg : Orthonormal ℝ g)
    (mu : Fin d → ℝ) (he : ∀i,W (g i)=mu i • g i) (R : ℝ) (x : H) :
    let y := x-∑i,inner ℝ (g i) x • g i
    (∀i,inner ℝ (g i) y=0) ∧
    inner ℝ ((R • (1:H →L[ℝ] H)-W) x) x =
      (∑i,(R-mu i)*(inner ℝ (g i) x)^2) +
        inner ℝ ((R • (1:H →L[ℝ] H)-W) y) y := by
  classical
  dsimp only
  let c : Fin d → ℝ := fun i=>inner ℝ (g i) x
  let z : H := ∑i,c i • g i
  let y : H := x-z
  have hy : ∀i,inner ℝ (g i) y=0 := by
    intro i
    change inner ℝ (g i) (x-∑i,c i • g i)=0
    rw [inner_sub_right,hg.inner_right_fintype]
    exact sub_self _
  refine ⟨hy,?_⟩
  let F : H →L[ℝ] H := R • 1-W
  have hF (i : Fin d) : F (g i)=(R-mu i) • g i := by
    simp only [F,sub_apply,smul_apply,one_apply_eq_self,he,sub_smul]
  have hFsym : ∀a b,inner ℝ (F a) b=inner ℝ a (F b) := by
    intro a b
    change inner ℝ (R • a-W a) b=inner ℝ a (R • b-W b)
    simp only [inner_sub_left,
      inner_sub_right,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    exact congrArg (fun t:ℝ=>R*inner ℝ a b-t) (hsym a b)
  have hzy : inner ℝ (F z) y=0 := by
    simp only [z,map_sum,map_smul,hF,sum_inner,inner_smul_left,
      RCLike.conj_to_real,hy,mul_zero,Finset.sum_const_zero]
  have hyz : inner ℝ (F y) z=0 := by
    rw [hFsym,real_inner_comm,hzy]
  have hzz : inner ℝ (F z) z=∑i,(R-mu i)*(c i)^2 := by
    simp only [z,map_sum,map_smul,hF,sum_inner,inner_smul_left,
      RCLike.conj_to_real,hg.inner_right_fintype]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change inner ℝ (F x) x=_
  have hx : x=z+y := by dsimp only [y]; abel
  calc
    inner ℝ (F x) x=inner ℝ (F (z+y)) (z+y) := by rw [←hx]
    _=inner ℝ (F z) z+inner ℝ (F y) y := by
      simp only [map_add,inner_add_left,inner_add_right,hzy,hyz,add_zero,zero_add]
    _=_ := by rw [hzz]

/-- No negative subspace of the shifted form can exceed the number of
actual eigenvalues above the threshold. The complement need only be
nonnegative; a threshold eigenvalue is allowed. -/
theorem finite_eigenfamily_threshold_bound {d : ℕ} (W : H →L[ℝ] H)
    (hsym : W.IsSymmetric) (g : Fin d → H) (hg : Orthonormal ℝ g)
    (mu : Fin d → ℝ) (he : ∀i,W (g i)=mu i • g i)
    (hpos : ∀x,(∀i,inner ℝ (g i) x=0)→
      0 ≤ inner ℝ (((1:H →L[ℝ] H)-W) x) x)
    {R : ℝ} (hR : 1≤R) {n : ℕ}
    (hn : n∈negativeDimensions (fun x=>inner ℝ ((R • (1:H →L[ℝ] H)-W) x) x)) :
    n≤Fintype.card {i : Fin d // R < mu i} := by
  classical
  obtain ⟨V,hV,rfl⟩:=hn
  let I := {i : Fin d // R < mu i}
  let T : V →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi fun i=>(innerSL ℝ (g i.val)).toLinearMap.comp V.subtype
  have hzero (v : V) (hv : T v=0) : v=0 := by
    apply Subtype.ext
    change (v:H)=0
    by_contra hv0
    have hneg:=hV v v.property hv0
    obtain ⟨hy,heq⟩:=finite_eigenfamily_form_split W hsym g hg mu he R (v:H)
    let y : H := (v:H)-∑i,inner ℝ (g i) (v:H) • g i
    have hp:=hpos y hy
    have hrem : 0 ≤ inner ℝ ((R • (1:H →L[ℝ] H)-W) y) y := by
      have hc : 0≤(R-1)*‖y‖^2 := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg _)
      simp only [sub_apply,one_apply_eq_self,inner_sub_left,
        smul_apply,inner_smul_left,RCLike.conj_to_real,real_inner_self_eq_norm_sq] at hp ⊢
      nlinarith
    have hsum : 0≤∑i,(R-mu i)*(inner ℝ (g i) (v:H))^2 := by
      apply Finset.sum_nonneg
      intro i hi
      by_cases hri : R < mu i
      · have hz:=congrFun hv (⟨i,hri⟩:I)
        change inner ℝ (g i) (v:H)=0 at hz
        simp only [hz,zero_pow (by decide : 2≠0),mul_zero,le_refl]
      · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hri)) (sq_nonneg _)
    dsimp only at hneg
    rw [heq] at hneg
    exact (not_lt_of_ge (add_nonneg hsum hrem)) hneg
  have hinj : Function.Injective T := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,hvw,sub_self]
  let : FiniteDimensional ℝ V := FiniteDimensional.of_injective T hinj
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one] using T.finrank_le_finrank_of_injective hinj

end PlanarArxiv.GroundStateEnergy
