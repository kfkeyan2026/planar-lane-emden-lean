import TransportCompactCurveTaylor
import TransportMixedJetInterchange

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem parameter_direction_contDiff_two (f : X×E→F) (hf : ContDiff ℝ 3 f)
    (a v : X) : ContDiff ℝ 2 (fun y=>fderiv ℝ (fun b=>f (b,y)) a v) := by
  have heq : (fun y=>fderiv ℝ (fun b=>f (b,y)) a v) =
      (fun y=>fderiv ℝ f (a,y) (v,0)) := by
    funext y
    have hi : HasFDerivAt (fun b:X=>(b,y)) (ContinuousLinearMap.inl ℝ X E) a := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ X E).hasFDerivAt (x:=a)).add_const ((0:X),y)
    have hh := ((hf.differentiable (by norm_num) (a,y)).hasFDerivAt.comp a hi).fderiv
    exact congrArg (fun A:X→L[ℝ]F=>A v) hh
  rw [heq]
  exact ((hf.fderiv_right (by norm_num : (2:ℕ∞ω)+1≤3)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

/-- A true joint C3 family has its first parameter Taylor remainder
small uniformly in the actual spatial two-jet norm on any compact set. -/
theorem compact_two_jet_parameter_taylor [FiniteDimensional ℝ X]
    {K : Set E} (hK : IsCompact K) (f : X×E→F) (hf : ContDiff ℝ 3 f) (a : X) :
    ∀ ε:ℝ,0<ε → ∀ᶠ b in 𝓝 a,∀ x∈K,∀ n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>f (b,y)-f (a,y)-
        fderiv ℝ (fun c=>f (c,y)) a (b-a)) x‖≤ε*‖b-a‖ := by
  intro ε hε
  have hj (j : Fin 3) : ∀ᶠ b in 𝓝 a,∀ x∈K,
      ‖iteratedFDeriv ℝ (j:ℕ) (fun y=>f (b,y)) x-
        iteratedFDeriv ℝ (j:ℕ) (fun y=>f (a,y)) x-
        iteratedFDeriv ℝ (j:ℕ) (fun y=>fderiv ℝ (fun c=>f (c,y)) a (b-a)) x‖≤
        ε*‖b-a‖ := by
    have h := compact_fiber_first_order_taylor hK
      (fun z:X×E=>iteratedFDeriv ℝ (j:ℕ) (fun y=>f (z.1,y)) z.2)
      (mixed_spatial_jet_contDiff f hf j (by omega)) a ε hε
    filter_upwards [h] with b hb
    intro x hx
    simpa only [mixed_parameter_spatial_jet f hf a (b-a) x j (by omega)] using hb x hx
  filter_upwards [Filter.eventually_all.mpr hj] with b hb
  intro x hx n hn
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
  have hfn (c:X) : ContDiff ℝ n (fun y=>f (c,y)) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast (show n≤3 by omega))
  have hDn := (parameter_direction_contDiff_two f hf a (b-a)).of_le hn'
  change ‖iteratedFDeriv ℝ n (((fun y=>f (b,y))-(fun y=>f (a,y)))-
    (fun y=>fderiv ℝ (fun c=>f (c,y)) a (b-a))) x‖≤_
  rw [iteratedFDeriv_sub_apply (f:=((fun y=>f (b,y))-(fun y=>f (a,y))))
      (g:=fun y=>fderiv ℝ (fun c=>f (c,y)) a (b-a)) ((hfn b).contDiffAt.sub (hfn a).contDiffAt) hDn.contDiffAt,
    iteratedFDeriv_sub_apply (hfn b).contDiffAt (hfn a).contDiffAt]
  exact hb ⟨n,by omega⟩ x hx

/-- The same genuine two-jet Taylor control follows an arbitrary
C1 parameter curve, including the spatial first derivative of its velocity. -/
theorem compact_two_jet_curve_taylor [FiniteDimensional ℝ X]
    {K : Set E} (hK : IsCompact K) (f : X×E→F) (hf : ContDiff ℝ 3 f)
    (γ : ℝ→X) (v:X) (hγ : HasDerivAt γ v 0) :
    ∀ ε:ℝ,0<ε → ∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,∀ n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>f (γ t,y)-f (γ 0,y)-
        t • fderiv ℝ (fun c=>f (c,y)) (γ 0) v) x‖≤ε*|t| := by
  intro ε hε
  have hj (j : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,
      ‖iteratedFDeriv ℝ (j:ℕ) (fun y=>f (γ t,y)) x-
        iteratedFDeriv ℝ (j:ℕ) (fun y=>f (γ 0,y)) x-
        t • iteratedFDeriv ℝ (j:ℕ)
          (fun y=>fderiv ℝ (fun c=>f (c,y)) (γ 0) v) x‖≤ε*|t| := by
    have h := compact_fiber_curve_taylor hK
      (fun z:X×E=>iteratedFDeriv ℝ (j:ℕ) (fun y=>f (z.1,y)) z.2)
      (mixed_spatial_jet_contDiff f hf j (by omega)) γ v hγ ε hε
    filter_upwards [h] with t ht
    intro x hx
    simpa only [mixed_parameter_spatial_jet f hf (γ 0) v x j (by omega)] using ht x hx
  filter_upwards [Filter.eventually_all.mpr hj] with t ht
  intro x hx n hn
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
  have hfn (c:X) : ContDiff ℝ n (fun y=>f (c,y)) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast (show n≤3 by omega))
  have hDn := (parameter_direction_contDiff_two f hf (γ 0) v).of_le hn'
  change ‖iteratedFDeriv ℝ n (((fun y=>f (γ t,y))-(fun y=>f (γ 0,y)))-
    (t • (fun y=>fderiv ℝ (fun c=>f (c,y)) (γ 0) v))) x‖≤_
  rw [iteratedFDeriv_sub_apply (f:=((fun y=>f (γ t,y))-(fun y=>f (γ 0,y))))
      (g:=t • (fun y=>fderiv ℝ (fun c=>f (c,y)) (γ 0) v)) ((hfn (γ t)).contDiffAt.sub (hfn (γ 0)).contDiffAt)
      (hDn.contDiffAt.const_smul t),
    iteratedFDeriv_sub_apply (hfn (γ t)).contDiffAt (hfn (γ 0)).contDiffAt,
    iteratedFDeriv_const_smul_apply hDn.contDiffAt]
  exact ht ⟨n,by omega⟩ x hx

end RadialPower.Transport
