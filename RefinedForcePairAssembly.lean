import ReducedForceCirclePairAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weighted_scalar_gradient_pair_sum {ι:Type*} [Fintype ι]
    (G:ι→E→ℝ) (a:ι→ℝ) (x:E) (hG:∀j,DifferentiableAt ℝ (G j) x) :
    (∑j,a j • (G j x,DeGiorgi.smoothGradField (G j) x))=
      (∑j,a j*G j x,DeGiorgi.smoothGradField (fun y=>∑j,a j*G j y) x) := by
  classical
  calc
    _ = ∑j,(a j*G j x,DeGiorgi.smoothGradField (fun y=>a j*G j y) x):=by
      apply Finset.sum_congr rfl
      intro j _
      exact scalar_gradient_pair_const_mul (G j) x (a j) (hG j)
    _ = _:=scalar_gradient_pair_sum (fun j y=>a j*G j y) x
      (fun j=>(hG j).const_mul (a j))

/-- Exact separately weighted Green fields are assembled before taking
the real spatial gradients of the sums. -/
theorem exact_weighted_force_pair_sum_identity {ι:Type*} [Fintype ι]
    (U V G:ι→E→ℝ) (x:E) (p:ℝ) (a b:ι→ℝ)
    (hU:∀j,DifferentiableAt ℝ (U j) x)
    (hV:∀j,DifferentiableAt ℝ (V j) x)
    (hG:∀j,DifferentiableAt ℝ (G j) x) :
    forcePairRepack
      (p • (∑j,(U j x,DeGiorgi.smoothGradField (U j) x))-
        ∑j,a j • (G j x,DeGiorgi.smoothGradField (G j) x),
       p • (∑j,(V j x,DeGiorgi.smoothGradField (V j) x))-
        ∑j,b j • (G j x,DeGiorgi.smoothGradField (G j) x))=
    p • (((∑j,U j x),(∑j,V j x)),
       (DeGiorgi.smoothGradField (fun y=>∑j,U j y) x,
        DeGiorgi.smoothGradField (fun y=>∑j,V j y) x))-
      (((∑j,a j*G j x),(∑j,b j*G j x)),
       (DeGiorgi.smoothGradField (fun y=>∑j,a j*G j y) x,
        DeGiorgi.smoothGradField (fun y=>∑j,b j*G j y) x)) := by
  rw [scalar_gradient_pair_sum U x hU,scalar_gradient_pair_sum V x hV,
    weighted_scalar_gradient_pair_sum G a x hG,weighted_scalar_gradient_pair_sum G b x hG]
  rfl

end RadialPower.ReducedEquations
