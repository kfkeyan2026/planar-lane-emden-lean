import TransportCompactTwoJetTaylor

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Transport

/-- Genuine C3 data have parameter differentials continuous in the uniform
spatial two-jet norm on every fixed compact set, with the direction norm
kept explicitly. -/
theorem parameter_two_jet_derivative_continuity
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K:Set E} (hK:IsCompact K) (f:P×E→F) (hf:ContDiff ℝ 3 f) (a:P) :
    ∀ε:ℝ,0<ε → ∀ᶠb in 𝓝 a,∀v:P,∀x∈K,∀j:ℕ,j≤2 →
      ‖iteratedFDeriv ℝ j (fun y=>fderiv ℝ (fun q=>f (q,y)) b v-
        fderiv ℝ (fun q=>f (q,y)) a v) x‖≤ε*‖v‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro ε hε
  have hj (j:Fin 3) : ∀ᶠb in 𝓝 a,∀v:P,∀x∈K,
      ‖iteratedFDeriv ℝ (j:ℕ) (fun y=>fderiv ℝ (fun q=>f (q,y)) b v-
        fderiv ℝ (fun q=>f (q,y)) a v) x‖≤ε*‖v‖ := by
    let S : P×E→E[×(j:ℕ)]→L[ℝ]F := fun z=>iteratedFDeriv ℝ j (fun y=>f (z.1,y)) z.2
    have hS : ContDiff ℝ 1 S := mixed_spatial_jet_contDiff f hf j (by omega)
    let D : P→K→P→L[ℝ](E[×(j:ℕ)]→L[ℝ]F) := fun q x=>
      (fderiv ℝ S (q,x)).comp (ContinuousLinearMap.inl ℝ P E)
    have hDc : Continuous (fun z:P×K=>D z.1 z.2) :=
      ((hS.continuous_fderiv (by norm_num)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).clm_comp continuous_const
    have hU := Continuous.tendstoUniformly D hDc a
    have hUb : ∀ᶠb in 𝓝 a,∀x:K,dist (D a x) (D b x)<ε :=
      (Metric.tendstoUniformly_iff (α:=P→L[ℝ](E[×(j:ℕ)]→L[ℝ]F))).mp hU ε hε
    filter_upwards [hUb] with b hb
    intro v x hx
    have he (q:P) : D q ⟨x,hx⟩ = fderiv ℝ (fun c=>iteratedFDeriv ℝ j (fun y=>f (c,y)) x) q := by
      have hi : HasFDerivAt (fun c:P=>(c,x)) (ContinuousLinearMap.inl ℝ P E) q := by
        simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
          ((ContinuousLinearMap.inl ℝ P E).hasFDerivAt (x:=q)).add_const ((0:P),x)
      exact (((hS.differentiable (by norm_num) (q,x)).hasFDerivAt.comp q hi).fderiv).symm
    have hn : ‖D b ⟨x,hx⟩-D a ⟨x,hx⟩‖≤ε := by
      have hh := (hb ⟨x,hx⟩).le
      rw [dist_eq_norm (D a ⟨x,hx⟩) (D b ⟨x,hx⟩),
        norm_sub_rev (D a ⟨x,hx⟩) (D b ⟨x,hx⟩)] at hh
      exact hh
    have hd (q:P) : ContDiff ℝ (j:ℕ) (fun y=>fderiv ℝ (fun c=>f (c,y)) q v) :=
      (parameter_direction_contDiff_two f hf q v).of_le (by exact_mod_cast (show (j:ℕ)≤2 by omega))
    change ‖iteratedFDeriv ℝ j ((fun y=>fderiv ℝ (fun q=>f (q,y)) b v)-
      (fun y=>fderiv ℝ (fun q=>f (q,y)) a v)) x‖≤ε*‖v‖
    rw [iteratedFDeriv_sub_apply (hd b).contDiffAt (hd a).contDiffAt,
      ←mixed_parameter_spatial_jet f hf b v x j (by omega),
      ←mixed_parameter_spatial_jet f hf a v x j (by omega),←he b,←he a,←sub_apply]
    exact ((D b ⟨x,hx⟩-D a ⟨x,hx⟩).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
  filter_upwards [Filter.eventually_all.mpr hj] with b hb
  intro v x hx j hj
  exact hb ⟨j,by omega⟩ v x hx

end RadialPower.ReducedEquations
