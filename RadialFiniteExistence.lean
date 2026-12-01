import RadialNonlinearContraction
import RadialShootingActualVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Globally defined regular functions that solve the original nonlinear
system on the specified finite interval. The source beyond the interval is
not prescribed. This interface will support compatible finite-interval gluing. -/
structure FiniteSolution (s R : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  fu : ℝ → ℝ
  fv : ℝ → ℝ
  equation_u : RegularEquation u du fu
  equation_v : RegularEquation v dv fv
  source_u : ∀ r ∈ Icc 0 R, fu r = -Real.exp (v r)
  source_v : ∀ r ∈ Icc 0 R, fv r = -Real.exp (u r)
  initial_u : u 0 = s
  initial_v : v 0 = 0
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0
  even_u : Function.Even u
  even_v : Function.Even v

lemma evenPotential_nonpos {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hn : ∀ t ≥ 0, f t ≤ 0) {r : ℝ} (hr : 0 ≤ r) : evenPotential f r ≤ 0 := by
  by_cases hz : r=0
  · simp [hz,evenPotential,radialPotential]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [evenPotential,abs_of_nonneg hr,potential_volterra hf hrp]
  have hi := intervalIntegral.integral_nonneg (μ := volume) (a := (0:ℝ)) (b := r)
    (f := fun t => -((t*Real.log (r/t))*f t)) hr (fun t ht =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (radial_log_kernel_bound hrp ht).1 (hn t ht.1)))
  rw [intervalIntegral.integral_neg] at hi
  linarith

/-- Banach's theorem constructs a solution on every finite interval, using
an exponentially weighted operator. The clipping is removed by the signs of
the constructed potentials, so the final source identities are untruncated. -/
def finiteSolution (s : ℝ) {R : ℝ} (hR : 0 ≤ R) : FiniteSolution s R := by
  let lam := 2*R*(1+Real.exp s)+1
  let T := nonlinearWeightedMap hR s lam
  have hT : ContractingWith (1/2) T := nonlinearWeightedMap_contracting hR s
  let z := hT.fixedPoint T
  have hz : T z = z := hT.fixedPoint_isFixedPt
  let fu := clippedSourceU hR lam z
  let fv := clippedSourceV hR s lam z
  let U := fun r => s+evenPotential fu r
  let V := evenPotential fv
  have hfu : ContinuousOn fu (Ici 0) := (clippedSourceU_continuous hR lam z).continuousOn
  have hfv : ContinuousOn fv (Ici 0) := (clippedSourceV_continuous hR s lam z).continuousOn
  have hU0 (r : ℝ) (hr : 0 ≤ r) : U r ≤ s := by
    have hp := evenPotential_nonpos hfu (fun t _ => (neg_nonpos.mpr (Real.exp_pos _).le)) hr
    dsimp [U]
    linarith
  have hV0 (r : ℝ) (hr : 0 ≤ r) : V r ≤ 0 :=
    evenPotential_nonpos hfv (fun t _ => (neg_nonpos.mpr (Real.exp_pos _).le)) hr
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
    change -Real.exp (min (weightedV hR lam z r) 0) = -Real.exp (V r)
    rw [(hfixed ⟨r,hr⟩).2,min_eq_left (hV0 r hr.1)]
  · intro r hr
    change -Real.exp (min (weightedU hR lam z r) s) = -Real.exp (U r)
    rw [(hfixed ⟨r,hr⟩).1,min_eq_left (hU0 r hr.1)]
  · simp [U,evenPotential,radialPotential]
  · simp [V,evenPotential,radialPotential]
  · simp [evenPotentialSlope]
  · simp [evenPotentialSlope]
  · intro r; simp only [U,evenPotential,abs_neg]
  · intro r; simp only [V,evenPotential,abs_neg]

end RadialShooting

#print axioms RadialShooting.evenPotential_nonpos
#print axioms RadialShooting.finiteSolution
