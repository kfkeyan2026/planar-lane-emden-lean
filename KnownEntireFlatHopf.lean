import KnownEntireCommonCenter
import PlaneLogBarrier
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace Metric
open scoped Topology
namespace PlanarPDE.KnownEntire

/-- Actual harmonic annulus comparison from the positive inner sphere and
nonnegative outer sphere. The barrier coefficient is chosen internally. -/
theorem positive_log_annulus_barrier {w : Plane → ℝ} (hw : ContDiff ℝ 2 w)
    (a : Plane) (hpos : ∀x,‖x-a‖<1 → 0<w x)
    (hnonneg : ∀x,‖x-a‖≤1 → 0≤w x)
    (hlap : ∀x,‖x-a‖<1 → Laplacian.laplacian w x≤0) :
    ∃ε:ℝ,0<ε ∧ ∀x,1/2<‖x-a‖ → ‖x-a‖<1 → -ε*Real.log ‖x-a‖≤w x := by
  have hc := hw.continuous
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall a (1/2:ℝ)).exists_isMinOn
    (by exact ⟨a,by simp⟩) hc.continuousOn
  have hzn : ‖z-a‖≤1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hm : 0<w z := hpos z (by linarith)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  let ε := w z/Real.log 2
  have he : 0<ε := div_pos hm hlog
  let A : Set Plane := {x | 1/2<‖x-a‖ ∧ ‖x-a‖<1}
  have hnorm : Continuous (fun x:Plane => ‖x-a‖) := (continuous_id.sub continuous_const).norm
  have hA : IsOpen A := (isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const)
  have hcl : closure A ⊆ {x:Plane | 1/2≤‖x-a‖ ∧ ‖x-a‖≤1} :=
    closure_minimal (fun _ hx => ⟨hx.1.le,hx.2.le⟩)
      ((isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const))
  have hcompact : IsCompact (closure A) :=
    (isCompact_closedBall a 1).of_isClosed_subset isClosed_closure (by
      intro x hx
      simpa only [mem_closedBall,dist_eq_norm] using (hcl hx).2)
  have hne (x:Plane) (hx:x∈closure A) : x≠a := by
    intro h
    have hh := (hcl hx).1
    simp only [h,sub_self,norm_zero] at hh
    linarith
  let B := PlaneLiouville.logBarrier a 0 (-ε) 1
  have hB (x:Plane) : B x = -ε*Real.log ‖x-a‖ := by
    simp only [B,PlaneLiouville.logBarrier,Real.log_one,sub_zero,zero_add]
  have hbc : ContinuousOn B (closure A) :=
    fun x hx => (PlaneLiouville.logBarrier_C2 (hne x hx) 0 (-ε) 1).continuousAt.continuousWithinAt
  have hcompare := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    (f:=fun x => B x-w x) (s:=A) (C:=0) hcompact
    (hbc.sub hc.continuousOn).upperSemicontinuousOn
    (fun x hx => (PlaneLiouville.logBarrier_C2 (hne x (interior_subset.trans subset_closure hx)) 0 (-ε) 1).sub hw.contDiffAt)
    (by
      intro x hx
      have hxa : x∈A := interior_subset hx
      have hb := PlaneLiouville.logBarrier_C2 (hne x (subset_closure hxa)) 0 (-ε) 1
      change 0≤Laplacian.laplacian (B-w) x
      rw [hb.laplacian_sub hw.contDiffAt]
      have hzero : Laplacian.laplacian B x=0 := PlaneLiouville.laplacian_logBarrier (hne x (subset_closure hxa)) 0 (-ε) 1
      rw [hzero]
      linarith [hlap x hxa.2])
    (by
      intro x hx
      have hb := hcl hx.1
      have hn : x∉A := by simpa only [hA.interior_eq] using hx.2
      have hedges : ‖x-a‖=1/2 ∨ ‖x-a‖=1 := by
        by_cases hh : 1/2<‖x-a‖
        · exact Or.inr (le_antisymm hb.2 (le_of_not_gt fun h => hn ⟨hh,h⟩))
        · exact Or.inl (le_antisymm (le_of_not_gt hh) hb.1)
      rw [hB]
      rcases hedges with hi | ho
      · have hxmin : w z≤w x := hmin (by simp only [mem_closedBall,dist_eq_norm,hi,le_refl])
        have hli : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
        rw [hi,hli]
        have heq : ε*Real.log 2=w z := div_mul_cancel₀ _ hlog.ne'
        nlinarith
      · rw [ho,Real.log_one,mul_zero]
        linarith [hnonneg x hb.2])
  exact ⟨ε,he,fun x hi ho => by
    have hh := hcompare x (subset_closure ⟨hi,ho⟩)
    rw [hB] at hh
    linarith⟩

/-- Flat-boundary Hopf conclusion derived by an actual interior tangent
ball and harmonic logarithmic comparison, without assuming a boundary slope. -/
theorem flat_halfplane_hopf {w : Plane → ℝ} (hw : ContDiff ℝ 2 w)
    {e : Plane} {s : ℝ} (he : ‖e‖=1)
    (hpos : ∀x,⟪e,x⟫_ℝ<s → 0<w x)
    (hlap : ∀x,⟪e,x⟫_ℝ<s → Laplacian.laplacian w x≤0)
    (hzero : ∀x,⟪e,x⟫_ℝ=s → w x=0) :
    ∀x₀,⟪e,x₀⟫_ℝ=s → fderiv ℝ w x₀ e<0 := by
  intro x₀ hx₀
  let a := x₀-e
  have hcoord (x:Plane) : ⟪e,x⟫_ℝ ≤ s-1+‖x-a‖ := by
    have hh := real_inner_le_norm e (x-a)
    simp only [inner_sub_right,he,one_mul] at hh
    have ha : ⟪e,a⟫_ℝ=s-1 := by
      simp only [a,inner_sub_right,hx₀,real_inner_self_eq_norm_sq,he,one_pow]
    rw [ha] at hh
    linarith
  obtain ⟨ε,hε,hbar⟩ := positive_log_annulus_barrier hw a
    (fun x hx => hpos x (by linarith [hcoord x]))
    (fun x hx => by
      have hle : ⟪e,x⟫_ℝ ≤ s := by linarith [hcoord x]
      rcases lt_or_eq_of_le hle with hl | heq
      · exact (hpos x hl).le
      · rw [hzero x heq])
    (fun x hx => hlap x (by linarith [hcoord x]))
  have hw0 : w x₀=0 := hzero x₀ hx₀
  have hp : HasDerivAt (fun t:ℝ => x₀-t • e) (-e) 0 := by
    convert! (hasDerivAt_const (0:ℝ) x₀).fun_sub ((hasDerivAt_id (0:ℝ)).smul_const e) using 1
    simp only [one_smul,zero_sub]
  have hdw : HasDerivAt (fun t:ℝ => w (x₀-t • e)) (-fderiv ℝ w x₀ e) 0 := by
    simpa only [zero_smul,sub_zero,map_neg,Function.comp_def] using
      (hw.differentiable (by norm_num) (x₀-(0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hdg : HasDerivAt (fun t:ℝ => -ε*Real.log (1-t)) ε 0 := by
    have hh := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0)).log (by norm_num)).const_mul (-ε)
    simpa using hh
  have hwlim := hdw.tendsto_slope_zero_right
  have hglim := hdg.tendsto_slope_zero_right
  have hbound : ε≤-fderiv ℝ w x₀ e := by
    apply le_of_tendsto_of_tendsto hglim hwlim
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t ht ht2
    have ht0 : 0<t := ht
    have heq : x₀-t • e-a=(1-t) • e := by dsimp only [a]; module
    have hn : ‖x₀-t • e-a‖=1-t := by
      rw [heq,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
    have hb := hbar (x₀-t • e) (by rw [hn]; linarith) (by rw [hn]; linarith)
    rw [hn] at hb
    simp only [zero_add,zero_smul,sub_zero,hw0,Real.log_one,mul_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht0.le)
  linarith

end PlanarPDE.KnownEntire
