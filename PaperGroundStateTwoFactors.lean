import PaperGroundStateBirmanSchwinger

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set ContinuousLinearMap
namespace PlanarArxiv.GroundStateIndex
open ProjectedSchur PaperRelativeIndex
variable {H Y:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def hilbertPairMap (A B:H→L[ℝ]Y):H→L[ℝ]WithLp 2 (Y×Y):=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).symm.toContinuousLinearMap.comp (A.prod B)

omit [CompleteSpace H] [CompleteSpace Y] in
theorem hilbertPairMap_apply (A B:H→L[ℝ]Y) (h:H):
    hilbertPairMap A B h=WithLp.toLp 2 (A h,B h):=rfl

theorem hilbertPairMap_adjoint (A B:H→L[ℝ]Y) (x:WithLp 2 (Y×Y)):
    (hilbertPairMap A B).adjoint x=A.adjoint x.fst+B.adjoint x.snd:=by
  apply ext_inner_right ℝ
  intro h
  rw[adjoint_inner_left,inner_add_left,adjoint_inner_left,adjoint_inner_left]
  rw[hilbertPairMap_apply]
  rfl

def plusFactor (A B:H→L[ℝ]Y):H→L[ℝ]WithLp 2 (Y×Y):=
  (1/Real.sqrt 2:ℝ) • hilbertPairMap A B

def minusFactor (A B:H→L[ℝ]Y):H→L[ℝ]WithLp 2 (Y×Y):=
  (1/Real.sqrt 2:ℝ) • hilbertPairMap A (-B)

theorem plusFactor_adjoint (A B:H→L[ℝ]Y) (x:WithLp 2 (Y×Y)):
    (plusFactor A B).adjoint x=(1/Real.sqrt 2:ℝ) • (A.adjoint x.fst+B.adjoint x.snd):=by
  simp only[plusFactor,map_smulₛₗ,starRingEnd_apply,star_trivial,smul_apply,hilbertPairMap_adjoint]

theorem minusFactor_adjoint (A B:H→L[ℝ]Y) (x:WithLp 2 (Y×Y)):
    (minusFactor A B).adjoint x=(1/Real.sqrt 2:ℝ) • (A.adjoint x.fst-B.adjoint x.snd):=by
  simp only[minusFactor,map_smulₛₗ,starRingEnd_apply,star_trivial,smul_apply,hilbertPairMap_adjoint,map_neg,neg_apply,sub_eq_add_neg]

private theorem half_square : (1/Real.sqrt 2:ℝ)^2=1/2:=by
  norm_num [div_pow,Real.sq_sqrt]

theorem factors_gram (A B:H→L[ℝ]Y):
    (minusFactor A B).adjoint.comp (minusFactor A B)=
      (1/2:ℝ) • (A.adjoint.comp A+B.adjoint.comp B) ∧
    (plusFactor A B).adjoint.comp (plusFactor A B)=
      (1/2:ℝ) • (A.adjoint.comp A+B.adjoint.comp B) ∧
    (minusFactor A B).adjoint.comp (plusFactor A B)=
      (1/2:ℝ) • (A.adjoint.comp A-B.adjoint.comp B) ∧
    (plusFactor A B).adjoint.comp (minusFactor A B)=
      (1/2:ℝ) • (A.adjoint.comp A-B.adjoint.comp B):=by
  have ha:=half_square
  constructor
  · ext h
    rw[comp_apply,minusFactor_adjoint]
    simp only[minusFactor,smul_apply,hilbertPairMap_apply,WithLp.smul_fst,WithLp.smul_snd,
      WithLp.toLp_fst,WithLp.toLp_snd,neg_apply,map_smul,map_neg,add_apply,comp_apply]
    calc
      _=((1/Real.sqrt 2:ℝ)^2) • (A.adjoint (A h)+B.adjoint (B h)):=by module
      _=_:=by rw[ha]
  constructor
  · ext h
    rw[comp_apply,plusFactor_adjoint]
    simp only[plusFactor,smul_apply,hilbertPairMap_apply,WithLp.smul_fst,WithLp.smul_snd,
      WithLp.toLp_fst,WithLp.toLp_snd,map_smul,add_apply,comp_apply]
    calc
      _=((1/Real.sqrt 2:ℝ)^2) • (A.adjoint (A h)+B.adjoint (B h)):=by module
      _=_:=by rw[ha]
  constructor
  · ext h
    rw[comp_apply,minusFactor_adjoint]
    simp only[plusFactor,smul_apply,hilbertPairMap_apply,WithLp.smul_fst,WithLp.smul_snd,
      WithLp.toLp_fst,WithLp.toLp_snd,map_smul,sub_apply,comp_apply]
    calc
      _=((1/Real.sqrt 2:ℝ)^2) • (A.adjoint (A h)-B.adjoint (B h)):=by module
      _=_:=by rw[ha]
  · ext h
    rw[comp_apply,plusFactor_adjoint]
    simp only[minusFactor,smul_apply,hilbertPairMap_apply,WithLp.smul_fst,WithLp.smul_snd,
      WithLp.toLp_fst,WithLp.toLp_snd,neg_apply,map_smul,map_neg,sub_apply,comp_apply]
    calc
      _=((1/Real.sqrt 2:ℝ)^2) • (A.adjoint (A h)-B.adjoint (B h)):=by module
      _=_:=by rw[ha]

theorem factors_auxiliary_form (A B:H→L[ℝ]Y) (z:Y×Y):
    ‖WithLp.toLp 2 z‖^2+‖(minusFactor A B).adjoint (WithLp.toLp 2 z)‖^2-
      ‖(plusFactor A B).adjoint (WithLp.toLp 2 z)‖^2=
      ‖z.1‖^2+‖z.2‖^2-2*inner ℝ ((A.comp B.adjoint) z.2) z.1:=by
  rw[WithLp.prod_norm_sq_eq_of_L2,minusFactor_adjoint,plusFactor_adjoint]
  simp only[WithLp.toLp_fst,WithLp.toLp_snd,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity :0≤(1/Real.sqrt 2:ℝ)),mul_pow,half_square]
  rw[←real_inner_self_eq_norm_sq (A.adjoint z.1-B.adjoint z.2),
    ←real_inner_self_eq_norm_sq (A.adjoint z.1+B.adjoint z.2)]
  simp only[inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,comp_apply]
  have hc:inner ℝ (A.adjoint z.1) (B.adjoint z.2)=inner ℝ (A (B.adjoint z.2)) z.1:=by
    rw[adjoint_inner_left A (B.adjoint z.2) z.1]
    exact real_inner_comm _ _
  rw[real_inner_comm (A.adjoint z.1) (B.adjoint z.2)]
  simp only[hc]
  ring

/-- The concrete two-weight factors discharge all factorization premises
of the exact Schur/Birman--Schwinger negative-dimension comparison. -/
theorem two_factor_schur_negativeDimensions (A B:H→L[ℝ]Y):
    negativeDimensions (fun h=>inner ℝ
      (schur ((1/2:ℝ) • (A.adjoint.comp A+B.adjoint.comp B))
        ((1/2:ℝ) • (A.adjoint.comp A-B.adjoint.comp B)) h) h)=
      negativeDimensions (fun y=>‖y‖^2-‖A (B.adjoint y)‖^2):=by
  obtain ⟨hU,hV,hUV,hVU⟩:=factors_gram A B
  have he:=schur_factor_negativeDimensions (minusFactor A B) (plusFactor A B)
    (hU.trans hV.symm) (hUV.trans hVU.symm)
  rw[hU,hUV] at he
  rw[he]
  let e:(Y×Y)≃ₗ[ℝ]WithLp 2 (Y×Y):=(WithLp.linearEquiv 2 ℝ (Y×Y)).symm
  rw[←negativeDimensions_equiv e _ (by simp)]
  change negativeDimensions (fun z:Y×Y=>‖WithLp.toLp 2 z‖^2+
    ‖(minusFactor A B).adjoint (WithLp.toLp 2 z)‖^2-
    ‖(plusFactor A B).adjoint (WithLp.toLp 2 z)‖^2)=_
  simp_rw[factors_auxiliary_form]
  exact crossed_pair_negativeDimensions (A.comp B.adjoint)

end PlanarArxiv.GroundStateIndex
