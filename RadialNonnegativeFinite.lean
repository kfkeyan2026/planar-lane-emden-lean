import RadialNonnegativeContraction
import RadialFiniteExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialNonnegative

structure FiniteSolution (D : SourceData) (s R : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  fu : ℝ → ℝ
  fv : ℝ → ℝ
  equation_u : RegularEquation u du fu
  equation_v : RegularEquation v dv fv
  source_u : ∀ r ∈ Icc 0 R, fu r = -D.F (v r)
  source_v : ∀ r ∈ Icc 0 R, fv r = -D.G (u r)
  initial_u : u 0 = s
  initial_v : v 0 = 0
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0
  even_u : Function.Even u
  even_v : Function.Even v

def finiteSolution (D : SourceData) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) : FiniteSolution D s R := by
  let lam := 2*R*D.L+1
  let T := weightedMap D hR s lam
  have hT : ContractingWith (1/2) T := weightedMap_contracting D hR s
  let z := hT.fixedPoint T
  have hz : T z = z := hT.fixedPoint_isFixedPt
  let fu := sourceU D hR lam z
  let fv := sourceV D hR lam z
  let U := fun r => s+evenPotential fu r
  let V := evenPotential fv
  have hfu : ContinuousOn fu (Ici 0) := (sourceU_continuous D hR lam z).continuousOn
  have hfv : ContinuousOn fv (Ici 0) := (sourceV_continuous D hR lam z).continuousOn
  have hfixed (r : RadialInterval R) :
      weightedU hR lam z r = U r ∧ weightedV hR lam z r = V r := by
    have he : z r = Real.exp (-lam*(r:ℝ)) • (U r,V r) := by
      exact (congrArg (fun a : WeightedPair R => a r) hz).symm
    have hexp : Real.exp (lam*(r:ℝ))*Real.exp (-lam*(r:ℝ))=1 := by
      rw [←Real.exp_add,show lam*(r:ℝ)+ -lam*(r:ℝ)=0 by ring,Real.exp_zero]
    constructor
    · dsimp [weightedU]
      rw [projIcc_val,he]
      change Real.exp (lam*(r:ℝ))*(Real.exp (-lam*(r:ℝ))*U r)=U r
      rw [←mul_assoc,hexp,one_mul]
    · dsimp [weightedV]
      rw [projIcc_val,he]
      change Real.exp (lam*(r:ℝ))*(Real.exp (-lam*(r:ℝ))*V r)=V r
      rw [←mul_assoc,hexp,one_mul]
  refine { u := U
           v := V
           du := evenPotentialSlope fu
           dv := evenPotentialSlope fv
           fu := fu
           fv := fv
           equation_u := (regularEquation_evenPotential hfu).const_add s
           equation_v := regularEquation_evenPotential hfv
           source_u := ?_
           source_v := ?_
           initial_u := ?_
           initial_v := ?_
           initial_du := ?_
           initial_dv := ?_
           even_u := ?_
           even_v := ?_ }
  · intro r hr
    change -D.F (weightedV hR lam z r) = -D.F (V r)
    rw [(hfixed ⟨r,hr⟩).2]
  · intro r hr
    change -D.G (weightedU hR lam z r) = -D.G (U r)
    rw [(hfixed ⟨r,hr⟩).1]
  · simp [U,evenPotential,radialPotential]
  · simp [V,evenPotential,radialPotential]
  · simp [evenPotentialSlope]
  · simp [evenPotentialSlope]
  · intro r; simp only [U,evenPotential,abs_neg]
  · intro r; simp only [V,evenPotential,abs_neg]

theorem FiniteSolution.agree {D : SourceData} {s R S r : ℝ} (a : FiniteSolution D s R)
    (b : FiniteSolution D s S) (hr : 0 ≤ r) (hrR : r ≤ R) (hrS : r ≤ S) :
    a.u r = b.u r ∧ a.v r = b.v r := by
  have hD := a.equation_u.sub b.equation_u
  have hE := a.equation_v.sub b.equation_v
  have hh := pair_forcing_bound hD hE (C := D.L) (H := 0)
    D.nonnegL le_rfl hr (fun t ht => ?_)
  · simp only [a.initial_u,b.initial_u,a.initial_v,b.initial_v,sub_self,
      abs_zero,add_zero,mul_zero,zero_mul] at hh
    have hU : |a.u r-b.u r| = 0 := by linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
    have hV : |a.v r-b.v r| = 0 := by linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hU),sub_eq_zero.mp (abs_eq_zero.mp hV)⟩
  · rw [a.source_u t ⟨ht.1,ht.2.trans hrR⟩,b.source_u t ⟨ht.1,ht.2.trans hrS⟩,
      a.source_v t ⟨ht.1,ht.2.trans hrR⟩,b.source_v t ⟨ht.1,ht.2.trans hrS⟩]
    simp only [neg_sub_neg,abs_sub_comm (D.F (b.v t)),abs_sub_comm (D.G (b.u t)),add_zero]
    nlinarith [D.lipschitzF (a.v t) (b.v t),D.lipschitzG (a.u t) (b.u t)]

end RadialNonnegative

#print axioms RadialNonnegative.finiteSolution
#print axioms RadialNonnegative.FiniteSolution.agree
