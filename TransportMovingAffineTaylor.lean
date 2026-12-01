import TransportSmoothAffineTaylor
import TransportAffineCrossTaylor
import TransportAffineErrorTaylor

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Simultaneous amplitude, affine geometry, and initial-parameter
Taylor expansion of the actual spatial two-jets. Only C2 of D is needed. -/
theorem moving_affine_two_jet_taylor
    (F:ℝ→E→ℝ) (D:E→ℝ)
    (hF:∀h,ContDiff ℝ 2 (F h)) (hF0:ContDiff ℝ 3 (F 0)) (hD:ContDiff ℝ 2 D)
    (hT:∀K:Set E,IsCompact K → ∀ε:ℝ,0 < ε → ∀ᶠ h in 𝓝 (0:ℝ),∀x∈K,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>F h y-F 0 y-h*D y) x‖≤ε*|h|)
    (a σ:ℝ→ℝ) (q:ℝ→ℝ×E) (a' σ':ℝ) (q':ℝ×E)
    (ha0:a 0=1) (hs0:σ 0=0) (hq0:q 0=(1,0))
    (ha:HasDerivAt a a' 0) (hs:HasDerivAt σ σ' 0) (hq:HasDerivAt q q' 0) :
    ∀K:Set E,IsCompact K → ∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈K,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>a t*F (σ t) ((q t).1 • y+(q t).2)-F 0 y-
        t*(a'*F 0 y+fderiv ℝ (F 0) y (q'.1 • y+q'.2)+σ'*D y)) x‖≤ε*|t| := by
  let R:=fun h:ℝ=>fun y:E=>F h y-F 0 y-h*D y
  have hR (h:ℝ) : ContDiff ℝ 2 (R h) :=
    ((hF h).sub (hF 0)).sub (contDiff_const.mul hD)
  let V:=fun y:E=>a'*F 0 y+fderiv ℝ (F 0) y (q'.1 • y+q'.2)
  have hV : ContDiff ℝ 2 V := by
    have heq : V=(fun y=>fderiv ℝ (fun c=>affineAmplitudeFamily (F 0) (c,y))
      (1,(1,0)) (a',q')) := by
      funext y
      exact (affineAmplitudeFamily_direction (F 0) hF0 a' q' y).symm
    rw [heq]
    exact parameter_direction_contDiff_two _ (affineAmplitudeFamily_contDiff _ hF0) _ _
  have hab : HasDerivAt (fun t=>a t*σ t) σ' 0 := by
    simpa only [ha0,hs0,mul_zero,one_mul,zero_add,Pi.mul_def] using ha.mul hs
  intro K hK ε hε
  have hε3 : 0 < ε/3 := by positivity
  have hS := smooth_affine_two_jet_taylor (F 0) hF0 a q a' q' ha0 hq0 ha hq K hK (ε/3) hε3
  have hC := affine_cross_two_jet_taylor D hD (fun t=>a t*σ t) q σ'
    (by simp only [hs0,mul_zero]) hq0 hab hq.continuousAt K hK (ε/3) hε3
  have hE := affine_error_two_jet_taylor R hR hT a σ q σ' hs0 hs ha.continuousAt
    hq.continuousAt K hK (ε/3) hε3
  filter_upwards [hS,hC,hE] with t htS htC htE
  let S:=fun y:E=>a t*F 0 ((q t).1 • y+(q t).2)-F 0 y-t*V y
  let C:=fun y:E=>(a t*σ t)*D ((q t).1 • y+(q t).2)-t*σ'*D y
  let Q:=fun y:E=>a t*R (σ t) ((q t).1 • y+(q t).2)
  have hmap : ContDiff ℝ 2 (fun y:E=>(q t).1 • y+(q t).2) :=
    (contDiff_const.smul contDiff_id).add contDiff_const
  have hSc : ContDiff ℝ 2 S :=
    ((contDiff_const.mul ((hF 0).comp hmap)).sub (hF 0)).sub (contDiff_const.mul hV)
  have hCc : ContDiff ℝ 2 C :=
    (contDiff_const.mul (hD.comp hmap)).sub (contDiff_const.mul hD)
  have hQc : ContDiff ℝ 2 Q := contDiff_const.mul ((hR (σ t)).comp hmap)
  have heq : (fun y=>a t*F (σ t) ((q t).1 • y+(q t).2)-F 0 y-
      t*(a'*F 0 y+fderiv ℝ (F 0) y (q'.1 • y+q'.2)+σ'*D y))=S+C+Q := by
    funext y
    dsimp [S,C,Q,R,V]
    ring
  intro x hx n hn
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
  rw [heq,iteratedFDeriv_add_apply (f:=S+C) (g:=Q) ((hSc.of_le hn').contDiffAt.add (hCc.of_le hn').contDiffAt)
      (hQc.of_le hn').contDiffAt,
    iteratedFDeriv_add_apply (hSc.of_le hn').contDiffAt (hCc.of_le hn').contDiffAt]
  calc
    _ ≤ (‖iteratedFDeriv ℝ n S x‖+‖iteratedFDeriv ℝ n C x‖)+‖iteratedFDeriv ℝ n Q x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ε/3)*|t|+(ε/3)*|t|+(ε/3)*|t| :=
      add_le_add (add_le_add (htS x hx n hn) (htC x hx n hn)) (htE x hx n hn)
    _ = ε*|t| := by ring

end RadialPower.Transport

