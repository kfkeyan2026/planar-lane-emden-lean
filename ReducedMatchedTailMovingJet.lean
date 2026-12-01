import ReducedQuantitativeTailMovingJet
import TransportMatchingHarmonicCurves

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter InnerProductSpace RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open Geometric ProjectionCell Transport ReducedEquations
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual matched finite tails have small moving values and gradients. -/
theorem uniform_matched_tail_moving_jet_bound
    {k₀ k₁ m l u E M B d R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hE:0≤E) (hM:0≤M) (hB:0≤B) (hd:0<d) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀hp:1<p,∀hq:1<κ*p,∀n:ℕ,∀z:(Fin n→Plane)→Fin n→ℝ×ℝ,∀ξ:Fin n→Plane,
      DifferentiableAt ℝ z ξ → ∀j:Fin n,
      |(z ξ j).1|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
      ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
      ∀v:Fin n→Plane,‖v‖≤1 → ∀x:Plane,d≤‖x-ξ j‖ → ‖x-ξ j‖≤R →
      ∀W:Plane,‖W‖≤B →
      let FU:=fun (t:ℝ) y=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) y
      let FV:=fun (t:ℝ) y=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) y
      let ru:=fun t:ℝ=>FU t (x+t • W)
      let rv:=fun t:ℝ=>FV t (x+t • W)
      let gu:=fun t:ℝ=>fderiv ℝ (FU t) (x+t • W)
      let gv:=fun t:ℝ=>fderiv ℝ (FV t) (x+t • W)
      ContDiffAt ℝ 2 (FU 0) x ∧ ContDiffAt ℝ 2 (FV 0) x ∧
      HasDerivAt ru (deriv ru 0) 0 ∧ HasDerivAt rv (deriv rv 0) 0 ∧
      HasDerivAt gu (deriv gu 0) 0 ∧ HasDerivAt gv (deriv gv 0) 0 ∧
      |ru 0|+‖gu 0‖+|deriv ru 0|+‖deriv gu 0‖+
        |rv 0|+‖gv 0‖+|deriv rv 0|+‖deriv gv 0‖≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hmain⟩:=uniform_actual_tail_moving_jet_bound (R:=R) hJ hk₀ hk hm hd hE
  refine ⟨P,2*C*(2*M+B+2),hP,by positivity,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv x hdx hxR W hW FU FV ru rv gu gv
  let L:=physicalMatchingL p κ z j
  let S:=physicalMatchingS p κ z j
  let path:=fun t:ℝ=>ξ+t • v
  have hFU:FU=(fun t y=>selectedTailAmplitude true p κ (L (path t))*
      selectedOriginalTail true (p,(κ,S (path t))) (Real.exp (L (path t))*‖y-(path t) j‖)):=by
    funext t y
    exact (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) y).1
  have hFV:FV=(fun t y=>selectedTailAmplitude false p κ (L (path t))*
      selectedOriginalTail false (p,(κ,S (path t))) (Real.exp (L (path t))*‖y-(path t) j‖)):=by
    funext t y
    exact (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) y).2
  obtain ⟨hL,hS,hξ,hvel'⟩:=matched_harmonic_transport_curves hp z ξ hz j hvel v hv
  have hX:HasDerivAt (fun t:ℝ=>x+t • W) W 0:=by
    simpa only [zero_smul,add_zero,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have hget (b:Bool):
      let F:=fun t y=>selectedTailAmplitude b p κ (L (path t))*
        selectedOriginalTail b (p,(κ,S (path t))) (Real.exp (L (path t))*‖y-(path t) j‖)
      let r:=fun t:ℝ=>F t (x+t • W)
      let g:=fun t:ℝ=>fderiv ℝ (F t) (x+t • W)
      ContDiffAt ℝ 2 (F 0) x ∧ HasDerivAt r (deriv r 0) 0 ∧ HasDerivAt g (deriv g 0) 0 ∧
        |r 0|+‖g 0‖+|deriv r 0|+‖deriv g 0‖≤C*(2*M+B+2)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p:=by
    have hh:=hmain p κ (S ξ) (z ξ j).1 hpP hκ hs hell b
      (fun t=>L (path t)) (fun t=>S (path t)) (fun t=>(path t) j)
      (fderiv ℝ L ξ v) (fderiv ℝ S ξ v) (v j)
      (by simp [path,L,physicalMatchingL]) (by simp [path]) hL hS hξ
      (fun t:ℝ=>x+t • W) W hX (by simpa [path] using hdx) (by simpa [path] using hxR)
    dsimp only at hh ⊢
    refine ⟨by simpa only [zero_smul,add_zero] using hh.1,hh.2.1,hh.2.2.1,?_⟩
    apply hh.2.2.2.trans
    have hcoef:1+|fderiv ℝ L ξ v|+‖v j‖+|fderiv ℝ S ξ v|+‖W‖≤2*M+B+2:=by
      dsimp only [L,S] at *
      linarith
    have he:0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p:=by positivity
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hC.le) he using 1 <;> ring
  have hu:=hget true
  have hvv:=hget false
  rw [←hFU] at hu
  rw [←hFV] at hvv
  refine ⟨hu.1,hvv.1,hu.2.1,hvv.2.1,hu.2.2.1,hvv.2.2.1,?_⟩
  have hh:=add_le_add hu.2.2.2 hvv.2.2.2
  dsimp only [ru,rv,gu,gv] at *
  convert hh using 1 <;> first | rfl | ring

end RadialPower.Matching
