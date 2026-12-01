import PaperBranchPeakPattern
import PaperConstructionSelectedPrescribedPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BranchSeparation
open RadialPower.ReducedEquations

theorem fixed_peak_height_limits {p k f g:ℕ→ℝ} {κ C:ℝ} (hp:Tendsto p atTop atTop)
    (hk:Tendsto k atTop (𝓝 κ)) (hkpos:0<κ) (h:∀ᶠn in atTop,
      |f n-Real.exp (1/(1+k n))*(1-Real.log (p n)/(k n*p n))|+
      |g n-Real.exp (k n/(1+k n))*(1-Real.log (p n)/p n)|≤C/p n) :
    Tendsto f atTop (𝓝 (Real.exp (1/(1+κ)))) ∧ Tendsto g atTop (𝓝 (Real.exp (κ/(1+κ)))) := by
  let L:=fun n=>Real.log (p n)/p n
  have hL:Tendsto L atTop (𝓝 0):=by
    simpa [L,Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hp
  have hLu:Tendsto (fun n=>Real.log (p n)/(k n*p n)) atTop (𝓝 0):=by
    have h':Tendsto (fun n=>(Real.log (p n)/p n)/k n) atTop (𝓝 (0/κ)):=hL.div hk hkpos.ne'
    simpa only [div_div,mul_comm (p _),zero_div] using h'
  have hden:1+κ≠0:=by positivity
  have hA:Tendsto (fun n=>Real.exp (1/(1+k n))) atTop (𝓝 (Real.exp (1/(1+κ)))):=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div (tendsto_const_nhds.add hk) hden)
  have hB:Tendsto (fun n=>Real.exp (k n/(1+k n))) atTop (𝓝 (Real.exp (κ/(1+κ)))):=
    Real.continuous_exp.continuousAt.tendsto.comp (hk.div (tendsto_const_nhds.add hk) hden)
  let a:=fun n=>Real.exp (1/(1+k n))*(1-Real.log (p n)/(k n*p n))
  let b:=fun n=>Real.exp (k n/(1+k n))*(1-Real.log (p n)/p n)
  have ha:Tendsto a atTop (𝓝 (Real.exp (1/(1+κ)))):=by
    simpa only [a,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.add_apply,Function.comp_apply,sub_zero,mul_one] using
      hA.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hLu)
  have hb:Tendsto b atTop (𝓝 (Real.exp (κ/(1+κ)))):=by
    simpa only [b,L,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.add_apply,Function.comp_apply,sub_zero,mul_one] using
      hB.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hL)
  have hC:Tendsto (fun n=>C/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hp).const_mul C
  have hf:Tendsto (fun n=>f n-a n) atTop (𝓝 0):=squeeze_zero_norm' (h.mono fun n hn=>
    (show ‖f n-a n‖≤_ from (le_add_of_nonneg_right (abs_nonneg (g n-b n)))).trans hn) hC
  have hg:Tendsto (fun n=>g n-b n) atTop (𝓝 0):=squeeze_zero_norm' (h.mono fun n hn=>
    (show ‖g n-b n‖≤_ from (le_add_of_nonneg_left (abs_nonneg (f n-a n)))).trans hn) hC
  exact ⟨by simpa only [Pi.add_apply,sub_add_cancel,zero_add] using hf.add ha,
    by simpa only [Pi.add_apply,sub_add_cancel,zero_add] using hg.add hb⟩

theorem localized_peak_pattern {D:Domain} {N:ℕ} [NeZero N] (a:Fin N→Plane)
    {r A:ℝ} (hr:0<r) (hA:0<A) (hball:∀i,closedBall (a i) r⊆D.region)
    (hsep:∀i j,i≠j→a j∉closedBall (a i) r)
    {u:ℕ→Plane→ℝ} (hc:∀n,ContinuousOn (u n) (closure D.region))
    (hout:VanishesOff D (Finset.univ.image a) u) (x:Fin N→ℕ→Plane)
    (hx:∀i n,x i n∈closedBall (a i) r) (hm:∀i n,IsMaxOn (u n) (closedBall (a i) r) (x i n))
    (ht:∀i,Tendsto (fun n=>u n (x i n)) atTop (𝓝 A)) :
    PeakPattern D (Finset.univ.image a) u A := by
  classical
  apply peakPattern_of_ball_maxima D a _ (by simp) _ hc hr hA hout x
    (fun i=>Eventually.of_forall (fun n=>subset_closure (hball i (hx i n)))) _ ht
    (fun i=>Eventually.of_forall (hm i))
  intro i
  apply Multicore.locations_tendsto_of_exterior_smallness (isCompact_closedBall _ _) (x i) (hx i) u
    (half_pos hA) (((ht i).eventually_const_lt (half_lt_self hA)).mono fun _ h=>h.le)
  intro K hK hsub hai ε hε
  apply hout K hK _ ε hε
  intro y hy
  refine ⟨subset_closure (hball i (hsub hy)),?_⟩
  rintro h
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
  by_cases hij:i=j
  · exact hai (hij ▸ hy)
  · exact hsep i j hij (hsub hy)

end PlanarArxiv.BranchSeparation
