import TransportCompactTwoJetTaylor
import TransportAffineJetContinuity

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial C2 Taylor error of an affine change is derived from
C3 of the original function, uniformly on a fixed compact set. -/
theorem affine_compact_two_jet_taylor {K : Set E} (hK : IsCompact K)
    (f:E→F) (hf:ContDiff ℝ 3 f) :
    ∀ ε:ℝ,0<ε → ∀ᶠ q : ℝ×E in 𝓝 (1,0),∀ x∈K,∀ n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>f (q.1 • y+q.2)-f y-
        fderiv ℝ f y ((q.1-1) • y+q.2)) x‖≤ε*‖q-(1,0)‖ := by
  let G : (ℝ×E)×E→F := fun z=>f (z.1.1 • z.2+z.1.2)
  have hG : ContDiff ℝ 3 G := hf.comp
    ((contDiff_fst.fst.smul contDiff_snd).add contDiff_fst.snd)
  have hd (y:E) (q:ℝ×E) :
      fderiv ℝ (fun c:ℝ×E=>G (c,y)) (1,0) (q-(1,0)) =
        fderiv ℝ f y ((q.1-1) • y+q.2) := by
    have hi : HasFDerivAt (fun c:ℝ×E=>c.1 • y+c.2)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight y+ContinuousLinearMap.snd ℝ ℝ E) (1,0) := by
      convert! ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((1:ℝ),(0:E)))).smul_const y).add
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1:ℝ),(0:E)))) using 1
    have hh := (hf.differentiable (by norm_num) ((1:ℝ) • y+0)).hasFDerivAt.comp (1,0) hi
    have he := congrArg (fun A:(ℝ×E)→L[ℝ]F=>A (q-(1,0))) hh.fderiv
    simpa [G,Function.comp_def] using he
  intro ε hε
  filter_upwards [compact_two_jet_parameter_taylor hK G hG (1,0) ε hε] with q hq
  intro x hx n hn
  have heq : (fun y=>G (q,y)-G ((1,0),y)-
      fderiv ℝ (fun c=>G (c,y)) (1,0) (q-(1,0))) =
      (fun y=>f (q.1 • y+q.2)-f y-fderiv ℝ f y ((q.1-1) • y+q.2)) := by
    funext y
    rw [hd]
    simp only [G,one_smul,add_zero]
  simpa only [heq] using hq x hx n hn

end RadialPower.Transport




