import ReducedC1FiniteWeightedPairAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RadialPower.ReducedEquations

/-- Retaining each exact finite coefficient removes the coefficient error
altogether, leaving only the genuine differentiable projection remainders. -/
theorem finite_exact_weighted_jet_remainder
    {Y ι:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    (F g e:ι→ℝ→Y) (c:ι→ℝ→ℝ) (e':ι→Y)
    (he:∀j,HasDerivAt (e j) (e' j) 0)
    {p de:ℝ} (hp:0<p)
    (hidentity:∀ᶠt in 𝓝 (0:ℝ),∀j,F j t=e j t+(c j t/p) • g j t)
    (heb:∀j,‖e j 0‖+‖e' j‖≤de) :
    let H:=fun t:ℝ=>p • (∑j,F j t)-∑j,c j t • g j t
    HasDerivAt H (p • (∑j,e' j)) 0 ∧
      ‖H 0‖+‖deriv H 0‖≤(Fintype.card ι:ℝ)*p*de := by
  classical
  dsimp only
  have hsum:HasDerivAt (fun t:ℝ=>∑j,e j t) (∑j,e' j) 0:=
    HasDerivAt.fun_sum (fun j _=>he j)
  have hd:=hsum.const_smul p
  have heq:(fun t:ℝ=>p • (∑j,F j t)-∑j,c j t • g j t)=ᶠ[𝓝 (0:ℝ)]
      (fun t:ℝ=>p • (∑j,e j t)) := by
    filter_upwards [hidentity] with t ht
    rw [Finset.smul_sum,←Finset.sum_sub_distrib,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ht j,smul_add,smul_smul]
    have hc:p*(c j t/p)=c j t:=by field_simp
    rw [hc,add_sub_cancel_right]
  have hactual:=hd.congr_of_eventuallyEq heq
  refine ⟨hactual,?_⟩
  have hzero:p • (∑j,F j 0)-∑j,c j 0 • g j 0=p • (∑j,e j 0):=heq.self_of_nhds
  rw [hactual.deriv,hzero,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  have hs:‖∑j,e j 0‖+‖∑j,e' j‖≤(Fintype.card ι:ℝ)*de:=by
    calc
      _ ≤ (∑j,‖e j 0‖)+(∑j,‖e' j‖):=add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ = ∑j,(‖e j 0‖+‖e' j‖):=(Finset.sum_add_distrib).symm
      _ ≤ ∑_:ι,de:=Finset.sum_le_sum (fun j _=>heb j)
      _ = _:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

end RadialPower.ReducedEquations
