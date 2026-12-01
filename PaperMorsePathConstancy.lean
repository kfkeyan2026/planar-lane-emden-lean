import PaperRelativeIndex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter ContinuousLinearMap
open scoped Topology
namespace PlanarArxiv.MorsePath
open PaperRelativeIndex InertiaStability
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The negative index has an actual operator-norm neighborhood of
constancy. The finite negative/positive splitting is constructed from
compactness and nondegeneracy, not supplied as a hypothesis. -/
theorem index_neighborhood (F:H→L[ℝ]H) (hc:IsCompactOperator (F-(1:H→L[ℝ]H)))
    (hs:IsSelfAdjoint F) (hker:∀x,F x=0→x=0):
    ∃d:ℕ,∃ε:ℝ,0<ε ∧IsGreatest (negativeDimensions (fun x=>inner ℝ (F x) x)) d ∧
      ∀A:H→L[ℝ]H,‖A-F‖<ε→IsGreatest (negativeDimensions (fun x=>inner ℝ (A x) x)) d:=by
  have hsK:IsSelfAdjoint (F-1):=hs.sub (IsSelfAdjoint.one _)
  obtain ⟨N,hfin,_,_,_,ε,δ,hε,hδ,hneg,hpos⟩:=
    PaperPositiveGap.exists_coercive_orthogonal_split (F-1) hc F
      (fun x=>by change F x=x+(F x-x);abel) hsK.isSymmetric hker
  let : FiniteDimensional ℝ N:=hfin
  let η:=min ε δ
  have hη:0<η:=lt_min hε hδ
  have hn:∀x∈N,inner ℝ (F x) x≤ -(η*‖x‖^2):=by
    intro x hx
    exact (hneg x hx).trans (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ε δ) (sq_nonneg _)))
  have hp:∀x∈N.orthogonal,η*‖x‖^2≤ inner ℝ (F x) x:=by
    intro x hx
    exact (mul_le_mul_of_nonneg_right (min_le_right ε δ) (sq_nonneg _)).trans (hpos x hx)
  refine ⟨Module.finrank ℝ N,η,hη,?_,?_⟩
  · exact (negative_index_stability hn hp (by simpa using hη : ‖F-F‖<η)).2.2.2
  · intro A hA
    exact (negative_index_stability hn hp hA).2.2.2

/-- Norm-continuous compact perturbations of the identity with zero
kernel have constant negative index on every connected parameter space. -/
theorem connected_index_constant {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F:X→H→L[ℝ]H) (hF:Continuous F)
    (hc:∀t,IsCompactOperator (F t-(1:H→L[ℝ]H))) (hs:∀t,IsSelfAdjoint (F t))
    (hker:∀t x,F t x=0→x=0):
    ∃d:ℕ,∀t,IsGreatest (negativeDimensions (fun x=>inner ℝ (F t x) x)) d:=by
  classical
  choose d ε hε hd hnear using fun t=>index_neighborhood (F t) (hc t) (hs t) (hker t)
  have hlocal:IsLocallyConstant d:=by
    apply (IsLocallyConstant.iff_eventually_eq d).mpr
    intro t
    have hn:∀ᶠs in 𝓝 t,‖F s-F t‖<ε t:=by
      simpa only[Metric.mem_ball,dist_eq_norm] using (hF.continuousAt (x:=t)).eventually (Metric.ball_mem_nhds _ (hε t))
    filter_upwards [hn] with s hs
    exact (hd s).unique (hnear t (F s) hs)
  by_cases hne:Nonempty X
  · let t0:X:=Classical.choice hne
    refine ⟨d t0,?_⟩
    intro t
    have he:d t=d t0:=hlocal.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
    simpa only[he] using hd t
  · exact ⟨0,fun t=>False.elim (hne ⟨t⟩)⟩

end PlanarArxiv.MorsePath
